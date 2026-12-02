#!/usr/bin/env python3
"""Regression tests for tools/gen_kernel_checks.py (row K0).

The kernel checks of the example proofs run as dune rules (tests/kernel/dune)
in each `dune build`, and outside dune through `gen_kernel_checks.py --run`, for
example by hand after a build.
Because nothing Requires a `.checked` or `.assumptions` stamp, a library missing
from tests/kernel/dune, an extra stale rule, a missing example assumptions rule,
or a command that diverges between the dune rules and `--run` would silently
weaken the check.

CI checks tests/kernel/dune against the build itself (`gen_kernel_checks.py
--check --theories _build/default/theories`).  This test reads neither that
file nor theories/Examples/: it renders a file of its own from the `Print
Libraries.` fixtures of tools/testdata/print-libraries/{9.2,9.3,dev}/, whose
names are its examples, and runs its rows on that file.  So a change that adds
an example, or a library to an example's closure, needs no new fixture here.

Cases (row K0):
- Presence of tools/gen_kernel_checks.py (a FAIL, not a traceback, when it is
  absent).
- `jobs()` gives a positive count where Python has no `os.sched_getaffinity`
  (macOS), also when `os.cpu_count()` gives None.
- `examples(root)` names the directories of a scratch root/theories/Examples/
  that hold a `Proof.v`; `fixture_examples(dir)` names the fixtures of each
  image.
- Parser (`loaded_libraries`): on each fixture of each image it agrees with
  the test's own parser, and finds libraries of the repository and installed
  ones; the 9.3 and dev fixtures name the same examples as 9.2, and give the
  same repository libraries.
- CLI `--print-libraries <9.2 fixtures> --out <file>` writes the test's file,
  and `--check --print-libraries <fixtures> --dune <file>` exits 0 on it for
  9.2, 9.3, and dev.
- CLI `--check --dune <copy>` exits 1 and names the offending library or example
  when a scratch copy of that file:
    1. lacks one repository library rule of the union;
    2. adds a rule for a library not in any example's closure (`StreamReset`);
    3. lacks one example's `.assumptions` rule;
    4. lacks the `installed.checked` rule;
  and when the file itself is checked against the 9.2 fixtures plus one more
  example (a fixture copied under a new name).
- Module agreement: `checks('%{workspace_root}/theories', '%{workspace_root}/tools',
  <repo libraries>, <examples>)` equals `read_dune(<file>)` target for target
  and argv for argv (and matches an independent s-expression parse of it).
- `--run` parity: `run()`, with the build's `Print Libraries.` and the running of
  the checks stubbed to record, runs the same targets and argvs as the dune rules,
  differing only by the substituted theories/tools directories (for each library
  rule, differing only by the `-Q` directory).

Runnable from any directory:
    python3 tools/test_kernel_checks.py
"""

import contextlib
import importlib.util
import io
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPT = os.path.join(HERE, "gen_kernel_checks.py")
FIXTURES_DIR = os.path.join(HERE, "testdata", "print-libraries")
IMAGES = ("9.2", "9.3", "dev")
REPO_PREFIX = "LinuxProcessSemantics."
# A real file of the repository that is in no example's Print Libraries closure.
EXTRA_LIB = "LinuxProcessSemantics.LinuxProcessSem.Checks.StreamReset"
EXTRA_VO = "%{workspace_root}/theories/LinuxProcessSem/Checks/StreamReset.vo"
# The name of the example that a fixture copied under a new name adds.
EXTRA_EXAMPLE = "extra_copy_ns"
LIB_NAME_RE = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)+")

failures = []


def expect(cond, what):
    if not cond:
        failures.append(what)
        print("FAIL: %s" % what)
    else:
        print("ok:   %s" % what)


def parse_sexps_with_spans(text):
    """Parse top-level dune s-expressions, returning [(start, end, form), ...]."""
    n = len(text)
    i = 0

    def skip():
        nonlocal i
        while i < n:
            c = text[i]
            if c in " \t\r\n":
                i += 1
            elif c == ";":
                while i < n and text[i] != "\n":
                    i += 1
            else:
                break

    def read_one():
        nonlocal i
        skip()
        if i >= n:
            return None
        c = text[i]
        if c == "(":
            i += 1
            items = []
            while True:
                skip()
                if i >= n:
                    raise ValueError("unclosed '(' in s-expression")
                if text[i] == ")":
                    i += 1
                    return items
                items.append(read_one())
        if c == ")":
            raise ValueError("unexpected ')' at %d" % i)
        if c == '"':
            i += 1
            buf = []
            while i < n:
                ch = text[i]
                if ch == "\\":
                    i += 1
                    if i >= n:
                        raise ValueError("unterminated escape")
                    esc = text[i]
                    buf.append({"n": "\n", "t": "\t", "r": "\r", '"': '"', "\\": "\\"}.get(esc, esc))
                    i += 1
                elif ch == '"':
                    i += 1
                    return "".join(buf)
                else:
                    buf.append(ch)
                    i += 1
            raise ValueError("unterminated string")
        start = i
        while i < n and text[i] not in " \t\r\n();\"":
            i += 1
        return text[start:i]

    out = []
    while True:
        skip()
        if i >= n:
            break
        start = i
        form = read_one()
        out.append((start, i, form))
    return out


def rule_target_and_run(form):
    """If FORM is a `(rule ...)`, return (target, run_argv), else None."""
    if not (isinstance(form, list) and form and form[0] == "rule"):
        return None
    fields = {}
    for item in form[1:]:
        if isinstance(item, list) and item and isinstance(item[0], str):
            fields[item[0]] = item[1:]
    target_vals = fields.get("target")
    if not (target_vals and len(target_vals) == 1 and isinstance(target_vals[0], str)):
        return None
    target = target_vals[0]

    def find_run(expr):
        if isinstance(expr, list) and expr:
            if expr[0] == "run":
                return expr[1:]
            for sub in expr:
                found = find_run(sub)
                if found is not None:
                    return found
        return None

    return target, find_run(fields.get("action") or [])


def drop_rule(text, target):
    """Return TEXT with the single `(rule (target TARGET) ...)` stanza removed, or None."""
    spans = parse_sexps_with_spans(text)
    hits = []
    for start, end, form in spans:
        parsed = rule_target_and_run(form)
        if parsed is not None and parsed[0] == target:
            hits.append((start, end))
    if len(hits) != 1:
        return None
    start, end = hits[0]
    return text[:start] + text[end:]


def ref_loaded_libraries(text):
    """Independent parser of one Print Libraries fixture (for cross-checking the module)."""
    seen = set()
    ordered = []
    active = False
    for line in text.splitlines():
        if line.startswith("END PRINT-LIBRARIES"):
            break
        if "Loaded library files" in line:
            active = True
            rest = line.split("Loaded library files", 1)[1]
            for name in LIB_NAME_RE.findall(rest):
                if name not in seen:
                    seen.add(name)
                    ordered.append(name)
            continue
        if active:
            for name in LIB_NAME_RE.findall(line):
                if name not in seen:
                    seen.add(name)
                    ordered.append(name)
    return ordered


def ref_fixture_examples(directory):
    """The names of the fixtures DIRECTORY/<name>.txt, sorted."""
    return sorted(f[:-len(".txt")] for f in os.listdir(directory) if f.endswith(".txt"))


class NoAffinity:
    """The os module as on macOS: no sched_getaffinity, and a cpu_count() that gives COUNT."""

    def __init__(self, count):
        self.count = count

    def __getattr__(self, name):
        if name == "sched_getaffinity":
            raise AttributeError(name)
        return getattr(os, name)

    def cpu_count(self):
        return self.count


def fixture_rows(mod, tmp):
    """The rows that read the fixtures and the file rendered from them, with TMP as scratch."""
    # --- examples(root), on a scratch root ----------------------------------
    root = os.path.join(tmp, "root")
    for name, files in (("b_ns", ("Proof.v",)), ("a_ns", ("Checker.v", "Proof.v")), ("c_ns", ("Other.v",))):
        directory = os.path.join(root, "theories", "Examples", name)
        os.makedirs(directory)
        for file in files:
            open(os.path.join(directory, file), "w").close()
    try:
        got = mod.examples(root)
    except Exception as exc:
        got = exc
    expect(
        got == ["a_ns", "b_ns"],
        "K0: examples(root) names the directories of root/theories/Examples/ that hold a Proof.v (got %r)" % (got,),
    )

    # --- fixture_examples(dir) and loaded_libraries(text), on each image -----
    names_by_image = {}
    repo_by_image = {}
    for image in IMAGES:
        img_dir = os.path.join(FIXTURES_DIR, image)
        names = ref_fixture_examples(img_dir)
        names_by_image[image] = names
        try:
            got = mod.fixture_examples(img_dir)
        except Exception as exc:
            got = exc
        expect(
            names and got == names,
            "K0: fixture_examples() names the %d fixtures of %s (got %r)" % (len(names), image, got),
        )
        union = []
        seen = set()
        parse_err = None
        for ex in names:
            with open(os.path.join(img_dir, ex + ".txt"), encoding="utf-8") as f:
                text = f.read()
            try:
                libs = mod.loaded_libraries(text)
            except Exception as exc:
                parse_err = "%s: %s" % (ex, exc)
                break
            ref_libs = ref_loaded_libraries(text)
            if not ref_libs or len(libs) != len(set(libs)) or libs != ref_libs:
                parse_err = "%s: got %d libs (unique %d), expected %d" % (
                    ex, len(libs), len(set(libs)), len(ref_libs)
                )
                break
            for lib in libs:
                if lib not in seen:
                    seen.add(lib)
                    union.append(lib)
        repo_libs = sorted(lib for lib in union if lib.startswith(REPO_PREFIX))
        repo_by_image[image] = repo_libs
        expect(
            parse_err is None and 0 < len(repo_libs) < len(union),
            "K0: loaded_libraries agrees with the test's parser on the %s fixtures, which load libraries of the "
            "repository and installed ones (%d libraries, %d of the repository%s)"
            % (image, len(union), len(repo_libs), "" if parse_err is None else "; " + parse_err),
        )
    for image in IMAGES[1:]:
        expect(
            names_by_image[image] == names_by_image["9.2"] and repo_by_image[image] == repo_by_image["9.2"],
            "K0: the %s fixtures name the same examples as 9.2 and give the same repository libraries" % image,
        )

    names = names_by_image["9.2"]
    repo_libs = repo_by_image["9.2"]
    expect(
        EXTRA_LIB not in repo_libs,
        "K0: negative-control library %s is outside the fixtures' union" % EXTRA_LIB,
    )

    # --- the test's file, rendered from the 9.2 fixtures ---------------------
    fixtures_92 = os.path.join(FIXTURES_DIR, "9.2")
    dune_file = os.path.join(tmp, "dune")
    r = subprocess.run(
        [sys.executable, SCRIPT, "--print-libraries", fixtures_92, "--out", dune_file],
        capture_output=True, text=True,
    )
    rendered = r.returncode == 0 and os.path.isfile(dune_file)
    expect(
        rendered,
        "K0: --print-libraries 9.2 --out <file> writes the test's file (rc=%d, out=%r, err=%r)"
        % (r.returncode, r.stdout.strip(), r.stderr.strip()),
    )
    if not rendered:
        return
    with open(dune_file, encoding="utf-8") as f:
        dune_text = f.read()

    def check(path, fixtures):
        """--check of the file PATH against the fixtures FIXTURES: (exit status, stdout and stderr)."""
        r = subprocess.run(
            [sys.executable, SCRIPT, "--check", "--print-libraries", fixtures, "--dune", path],
            capture_output=True, text=True,
        )
        return r.returncode, r.stdout + "\n" + r.stderr

    # --- CLI --check on the rendered file (all 3 fixture images) -------------
    for image in IMAGES:
        rc, combined = check(dune_file, os.path.join(FIXTURES_DIR, image))
        expect(
            rc == 0,
            "K0: --check --print-libraries %s exits 0 on the file rendered from 9.2 (rc=%d, msg=%r)"
            % (image, rc, combined.strip()),
        )

    # --- CLI --check negative controls on scratch copies of the rendered file
    def check_copy(name, text):
        """--check of TEXT, written to tmp/NAME, against the 9.2 fixtures: (exit status, stdout and stderr)."""
        path = os.path.join(tmp, name)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        return check(path, fixtures_92)

    # 1. Missing one library rule of the union.
    dropped_lib = (
        "LinuxProcessSemantics.Examples.tail1_ns.Proof"
        if "LinuxProcessSemantics.Examples.tail1_ns.Proof" in repo_libs
        else repo_libs[0]
    )
    missing_lib_text = drop_rule(dune_text, dropped_lib + ".checked")
    if missing_lib_text is None:
        expect(False, "K0: could not locate rule for %s.checked in the rendered file" % dropped_lib)
    else:
        rc, combined = check_copy("dune.missing_lib", missing_lib_text)
        expect(
            rc == 1 and dropped_lib in combined,
            "K0: --check exits 1 naming missing library %s (rc=%d, msg=%r)"
            % (dropped_lib, rc, combined.strip()),
        )

    # 2. Extra rule for a library not in any closure.
    extra_rule = (
        "\n(rule\n"
        " (target %s.checked)\n"
        " (deps %s %%{bin:rocqchk} (sandbox none))\n"
        " (action\n"
        "  (progn\n"
        "   (run rocqchk -silent -Q %%{workspace_root}/theories LinuxProcessSemantics -norec %s)\n"
        "   (write-file %%{target} \"\"))))\n"
        % (EXTRA_LIB, EXTRA_VO, EXTRA_LIB)
    )
    rc, combined = check_copy("dune.extra_lib", dune_text + extra_rule)
    expect(
        rc == 1 and EXTRA_LIB in combined,
        "K0: --check exits 1 naming extra library %s (rc=%d, msg=%r)"
        % (EXTRA_LIB, rc, combined.strip()),
    )

    # 3. Missing assumptions rule for one example.
    dropped_ex = names[0]
    missing_ex_text = drop_rule(dune_text, dropped_ex + ".assumptions")
    if missing_ex_text is None:
        expect(False, "K0: could not locate rule for %s.assumptions in the rendered file" % dropped_ex)
    else:
        rc, combined = check_copy("dune.missing_assumptions", missing_ex_text)
        expect(
            rc == 1 and dropped_ex in combined,
            "K0: --check exits 1 naming missing assumptions example %s (rc=%d, msg=%r)"
            % (dropped_ex, rc, combined.strip()),
        )

    # 4. Missing installed-libraries rule.  The copy's path, which --check prints on every line, names
    #    "installed" too, so only the problem line that differences() prints shows the rule was noticed.
    missing_inst_text = drop_rule(dune_text, "installed.checked")
    if missing_inst_text is None:
        expect(False, "K0: could not locate rule for installed.checked in the rendered file")
    else:
        rc, combined = check_copy("dune.missing_installed", missing_inst_text)
        expect(
            rc == 1 and "no rule checks the installed libraries" in combined,
            "K0: --check exits 1 naming missing installed.checked rule (rc=%d, msg=%r)"
            % (rc, combined.strip()),
        )

    # 5. One example more in the fixtures: a copy of the first fixture under a new name, its BEGIN and END
    #    lines naming the new example.  The rendered file has no rules for it.
    extra_dir = os.path.join(tmp, "fixtures-extra")
    shutil.copytree(fixtures_92, extra_dir)
    with open(os.path.join(fixtures_92, names[0] + ".txt"), encoding="utf-8") as f:
        extra_text = re.sub(
            r"^((?:BEGIN|END) PRINT-LIBRARIES )%s(?= |$)" % re.escape(names[0]),
            lambda m: m.group(1) + EXTRA_EXAMPLE, f.read(), flags=re.M,
        )
    with open(os.path.join(extra_dir, EXTRA_EXAMPLE + ".txt"), "w", encoding="utf-8") as f:
        f.write(extra_text)
    rc, combined = check(dune_file, extra_dir)
    expect(
        rc == 1 and "no assumptions rule for the example %s" % EXTRA_EXAMPLE in combined,
        "K0: --check exits 1 naming the example %s that the fixtures add (rc=%d, msg=%r)"
        % (EXTRA_EXAMPLE, rc, combined.strip()),
    )

    # --- Module parity: checks() == read_dune() and --run substitution ------
    try:
        rule_checks = mod.checks("%{workspace_root}/theories", "%{workspace_root}/tools", repo_libs, names)
        dune_checks = mod.read_dune(dune_file)
        indep_checks = [
            parsed for _, _, form in parse_sexps_with_spans(dune_text)
            if (parsed := rule_target_and_run(form)) is not None
        ]
        expect(
            rule_checks == dune_checks,
            "K0: checks('%%{workspace_root}/theories', '%%{workspace_root}/tools', ...) == read_dune(<rendered file>) "
            "(%d rules vs %d)" % (len(rule_checks), len(dune_checks)),
        )
        expect(
            dune_checks == indep_checks,
            "K0: read_dune(<rendered file>) agrees with independent s-exp parse (%d rules)" % len(indep_checks),
        )

        # --run: run() itself, with the build's Print Libraries and the running of the checks stubbed to
        # record, so that the row reads the commands run() would run.  They must differ from the rules
        # only by the substituted directories: run() names the real tools directory, its own.
        sub_theories = "/run/theories"
        sub_tools = mod.HERE
        recorded = []
        real = mod.libraries_from_build, mod.run_checks
        mod.libraries_from_build = lambda theories, names: list(repo_libs)
        mod.run_checks = lambda pairs: recorded.extend(pairs) or []
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                mod.run(sub_theories, names)
        finally:
            mod.libraries_from_build, mod.run_checks = real
        # run() runs the installed-libraries check before the others; compare in the rules' order.
        order = {t: i for i, (t, _) in enumerate(rule_checks)}
        run_checks = sorted(recorded, key=lambda p: order.get(p[0], len(order)))
        sub_mismatches = []
        lib_mismatches = []
        if len(run_checks) != len(rule_checks):
            sub_mismatches.append("length %d != %d" % (len(run_checks), len(rule_checks)))
        else:
            for (t_rule, a_rule), (t_run, a_run) in zip(rule_checks, run_checks):
                expected_run = [
                    tok.replace("%{workspace_root}/theories", sub_theories)
                       .replace("%{workspace_root}/tools", sub_tools)
                    for tok in a_rule
                ]
                if t_run != t_rule or a_run != expected_run:
                    sub_mismatches.append((t_rule, a_rule, a_run))
                if t_rule.endswith(".checked") and t_rule != "installed.checked":
                    diffs = [
                        (idx, x, y)
                        for idx, (x, y) in enumerate(zip(a_rule, a_run))
                        if x != y
                    ]
                    if len(a_rule) != len(a_run) or diffs != [(3, "%{workspace_root}/theories", sub_theories)]:
                        lib_mismatches.append((t_rule, diffs))
        expect(
            not sub_mismatches and not lib_mismatches,
            "K0: --run (run() with its checks recorded) differs from dune rules only by substituted directories "
            "(mismatches=%r, lib_mismatches=%r)" % (sub_mismatches[:3], lib_mismatches[:3]),
        )
    except Exception as exc:
        expect(False, "K0: checks()/read_dune() parity raised: %s" % exc)


def main():
    has_script = os.path.isfile(SCRIPT)
    expect(has_script, "K0: tools/gen_kernel_checks.py exists (%s)" % SCRIPT)

    if not has_script:
        print("\n%d failure(s): tools/gen_kernel_checks.py is missing" % len(failures))
        return 1

    sys.dont_write_bytecode = True
    try:
        spec = importlib.util.spec_from_file_location("gen_kernel_checks", SCRIPT)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        expect(True, "K0: imported tools/gen_kernel_checks.py")
    except Exception as exc:
        expect(False, "K0: import tools/gen_kernel_checks.py failed: %s" % exc)
        print("\n%d failure(s)" % len(failures))
        return 1

    # --- jobs() where Python has no os.sched_getaffinity, as on macOS --------
    for count in (os.cpu_count(), None):
        mod.os = NoAffinity(count)
        try:
            got = mod.jobs()
        except Exception as exc:
            got = "%s: %s" % (type(exc).__name__, exc)
        finally:
            mod.os = os
        expect(
            type(got) is int and got > 0,
            "K0: jobs() with no os.sched_getaffinity and os.cpu_count() = %r gives a positive count (got %r)"
            % (count, got),
        )

    with tempfile.TemporaryDirectory(prefix="kernel_checks_test_") as tmp:
        fixture_rows(mod, tmp)

    if failures:
        print("\n%d failure(s)" % len(failures))
        return 1
    print("all kernel_checks tests passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
