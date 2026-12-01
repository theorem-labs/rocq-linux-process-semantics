#!/usr/bin/env python3
"""Regression tests for tools/gen_kernel_checks.py and tests/kernel/dune (row K0).

The kernel checks of the example proofs run as dune rules (tests/kernel/dune)
in each `dune build`, and outside dune through `gen_kernel_checks.py --run`, for
example by hand after a build.
Because nothing Requires a `.checked` or `.assumptions` stamp, a library missing
from tests/kernel/dune, an extra stale rule, a missing example assumptions rule,
or a command that diverges between the dune rules and `--run` would silently
weaken the check.

Cases (row K0):
- Presence of tools/gen_kernel_checks.py and tests/kernel/dune (a FAIL, not a
  traceback, when either is absent).
- Parser (`loaded_libraries`): across the 13 `Print Libraries.` fixtures under
  tools/testdata/print-libraries/{9.2,9.3,dev}/, the 9.2 union yields 672 unique
  libraries (273 starting `LinuxProcessSemantics.`), and 9.3 and dev yield the
  exact same 273 repository libraries.
- `examples(root)` matches the directories under theories/Examples/ holding a
  `Proof.v` (13 examples).
- CLI `--check --print-libraries <fixtures>` exits 0 on the real
  tests/kernel/dune for 9.2, 9.3, and dev.
- CLI `--check --dune <copy>` exits 1 and names the offending library or example
  when a scratch copy of tests/kernel/dune:
    1. lacks one repository library rule of the union;
    2. adds a rule for a library not in any example's closure (`StreamReset`);
    3. lacks one example's `.assumptions` rule;
    4. lacks the `installed.checked` rule.
- Module agreement: `checks('%{workspace_root}/theories', '%{workspace_root}/tools',
  <repo libraries>, examples(root))` equals `read_dune('tests/kernel/dune')`
  target for target and argv for argv (and matches an independent s-expression
  parse of tests/kernel/dune).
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
ROOT = os.path.dirname(HERE)
SCRIPT = os.path.join(HERE, "gen_kernel_checks.py")
DUNE_FILE = os.path.join(ROOT, "tests", "kernel", "dune")
EXAMPLES_DIR = os.path.join(ROOT, "theories", "Examples")
FIXTURES_DIR = os.path.join(HERE, "testdata", "print-libraries")
IMAGES = ("9.2", "9.3", "dev")
REPO_PREFIX = "LinuxProcessSemantics."
# A real file of the repository that is in no example's Print Libraries closure.
EXTRA_LIB = "LinuxProcessSemantics.LinuxProcessSem.Checks.StreamReset"
EXTRA_VO = "%{workspace_root}/theories/LinuxProcessSem/Checks/StreamReset.vo"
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


def ref_examples():
    return sorted(
        name for name in os.listdir(EXAMPLES_DIR)
        if os.path.isfile(os.path.join(EXAMPLES_DIR, name, "Proof.v"))
    )


def main():
    has_script = os.path.isfile(SCRIPT)
    has_dune = os.path.isfile(DUNE_FILE)
    expect(has_script, "K0: tools/gen_kernel_checks.py exists (%s)" % SCRIPT)
    expect(has_dune, "K0: tests/kernel/dune exists (%s)" % DUNE_FILE)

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

    # --- examples(root) ------------------------------------------------------
    want_examples = ref_examples()
    try:
        got_examples = mod.examples(ROOT)
        expect(
            got_examples == want_examples and len(got_examples) >= 13,
            "K0: examples(ROOT) matches theories/Examples/*/Proof.v (%d examples)" % len(want_examples),
        )
    except Exception as exc:
        expect(False, "K0: examples(ROOT) raised: %s" % exc)
        got_examples = want_examples

    # --- loaded_libraries(text) across 9.2, 9.3, dev fixtures ---------------
    repo_by_image = {}
    for image in IMAGES:
        img_dir = os.path.join(FIXTURES_DIR, image)
        union = []
        seen = set()
        parse_ok = True
        parse_err = None
        for ex in want_examples:
            fpath = os.path.join(img_dir, ex + ".txt")
            if not os.path.isfile(fpath):
                parse_ok = False
                parse_err = "missing fixture %s" % fpath
                break
            with open(fpath, encoding="utf-8") as f:
                text = f.read()
            try:
                libs = mod.loaded_libraries(text)
            except Exception as exc:
                parse_ok = False
                parse_err = "%s: %s" % (ex, exc)
                break
            ref_libs = ref_loaded_libraries(text)
            if len(libs) != len(set(libs)) or libs != ref_libs:
                parse_ok = False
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
        if image == "9.2":
            expect(
                parse_ok and len(union) == 672 and len(repo_libs) == 273,
                "K0: loaded_libraries on 9.2 fixtures yields 672 union / 273 repo libraries "
                "(got %d / %d%s)" % (len(union), len(repo_libs), "" if parse_ok else "; " + str(parse_err)),
            )
        else:
            expect(
                parse_ok and len(repo_libs) == 273 and repo_libs == repo_by_image["9.2"],
                "K0: loaded_libraries on %s fixtures yields same 273 repo libraries as 9.2 "
                "(got %d union / %d repo%s)" % (image, len(union), len(repo_libs), "" if parse_ok else "; " + str(parse_err)),
            )

    repo_libs = repo_by_image.get("9.2", [])
    expect(
        EXTRA_LIB not in repo_libs,
        "K0: negative-control library %s is outside the fixtures' union" % EXTRA_LIB,
    )

    if not has_dune:
        print("\n%d failure(s): tests/kernel/dune is missing" % len(failures))
        return 1

    # --- CLI --check on real tests/kernel/dune (all 3 fixture images) -------
    for image in IMAGES:
        img_dir = os.path.join(FIXTURES_DIR, image)
        r = subprocess.run(
            [sys.executable, SCRIPT, "--check", "--print-libraries", img_dir],
            capture_output=True, text=True,
        )
        expect(
            r.returncode == 0,
            "K0: --check --print-libraries %s exits 0 on real tests/kernel/dune (rc=%d, out=%r, err=%r)"
            % (image, r.returncode, r.stdout.strip(), r.stderr.strip()),
        )

    # --- CLI --check negative controls on scratch copies of tests/kernel/dune
    with open(DUNE_FILE, encoding="utf-8") as f:
        dune_text = f.read()

    tmp = tempfile.mkdtemp(prefix="kernel_checks_test_")
    try:
        fixtures_92 = os.path.join(FIXTURES_DIR, "9.2")

        def check_copy(name, text):
            """--check of TEXT, written to tmp/NAME, against the 9.2 fixtures: (exit status, stdout and stderr)."""
            path = os.path.join(tmp, name)
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            r = subprocess.run(
                [sys.executable, SCRIPT, "--check", "--print-libraries", fixtures_92, "--dune", path],
                capture_output=True, text=True,
            )
            return r.returncode, r.stdout + "\n" + r.stderr

        # 1. Missing one library rule of the union.
        dropped_lib = (
            "LinuxProcessSemantics.Examples.tail1_ns.Proof"
            if "LinuxProcessSemantics.Examples.tail1_ns.Proof" in repo_libs
            else repo_libs[0]
        )
        missing_lib_text = drop_rule(dune_text, dropped_lib + ".checked")
        if missing_lib_text is None:
            expect(False, "K0: could not locate rule for %s.checked in tests/kernel/dune" % dropped_lib)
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
        dropped_ex = want_examples[0]
        missing_ex_text = drop_rule(dune_text, dropped_ex + ".assumptions")
        if missing_ex_text is None:
            expect(False, "K0: could not locate rule for %s.assumptions in tests/kernel/dune" % dropped_ex)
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
            expect(False, "K0: could not locate rule for installed.checked in tests/kernel/dune")
        else:
            rc, combined = check_copy("dune.missing_installed", missing_inst_text)
            expect(
                rc == 1 and "no rule checks the installed libraries" in combined,
                "K0: --check exits 1 naming missing installed.checked rule (rc=%d, msg=%r)"
                % (rc, combined.strip()),
            )
    finally:
        shutil.rmtree(tmp)

    # --- Module parity: checks() == read_dune() and --run substitution ------
    try:
        rule_checks = mod.checks("%{workspace_root}/theories", "%{workspace_root}/tools", repo_libs, got_examples)
        dune_checks = mod.read_dune(DUNE_FILE)
        indep_checks = [
            parsed for _, _, form in parse_sexps_with_spans(dune_text)
            if (parsed := rule_target_and_run(form)) is not None
        ]
        expect(
            rule_checks == dune_checks,
            "K0: checks('%%{workspace_root}/theories', '%%{workspace_root}/tools', ...) == read_dune(tests/kernel/dune) "
            "(%d rules vs %d)" % (len(rule_checks), len(dune_checks)),
        )
        expect(
            dune_checks == indep_checks,
            "K0: read_dune(tests/kernel/dune) agrees with independent s-exp parse (%d rules)" % len(indep_checks),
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
                mod.run(sub_theories, got_examples)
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

    if failures:
        print("\n%d failure(s)" % len(failures))
        return 1
    print("all kernel_checks tests passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
