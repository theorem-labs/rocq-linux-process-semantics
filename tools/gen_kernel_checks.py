#!/usr/bin/env python3
"""gen_kernel_checks.py: the kernel checks of the example proofs, as one list.

The compiled example proofs are checked again by rocqchk, outside the
compile that made them, and the assumptions of each are audited.  The
checks are one list, which this script holds:

  - one `rocqchk -norec` run for each library of this repository that an
    example's Checker loads: the union, over the examples, of the
    libraries that `Print Libraries.` lists after `Require` of the
    example's Checker;
  - one check of the installed libraries of that union (Stdlib, Corelib,
    stdpp, Flocq, ReadFile), which `--installed` finds when it runs and
    checks with `rocqchk -norec` each;
  - one assumptions audit for each example, tools/check_assumptions.py.

`rocqchk -norec L` loads L's closure with the checksums checked, and
checks L alone.  So each run loads only its library's own closure, and no
library is checked with universe constraints from outside its own closure
loaded, as one rocqchk run over an example's whole closure would check
it; and a library that several examples load is checked once.

A `dune build` runs the list as the rules of tests/kernel/dune, which this
script writes; that file's header says why each rule depends on what it
does.  `--run` runs the same list outside dune.  Both take each command
from checks(), so the rules and `--run` cannot differ.

The examples are the directories theories/Examples/<name>/ that hold a
Proof.v, found from this script's own place in the repository (its `..`),
not from the current directory; with --print-libraries, they are the
names of the fixtures instead.  A library of this repository is a name
that starts with `LinuxProcessSemantics.`, and LinuxProcessSemantics.A.B.C
is the file theories/A/B/C.vo.

The list of libraries comes from one of two sources:

  --theories DIR         DIR is the build directory of the theories,
                         _build/default/theories after `dune build`.  For
                         each example, `rocq c -Q DIR LinuxProcessSemantics`
                         compiles a scratch file that holds
                         `From LinuxProcessSemantics.Examples.<name> Require
                         Checker.` and `Print Libraries.`, and the script
                         reads what it prints.
  --print-libraries DIR  DIR/<name>.txt holds that output for each example
                         <name>, and the examples are the names of these
                         files: the fixtures of tools/testdata/
                         print-libraries/<image>/ hold what the 9.2, 9.3
                         and dev images print.  It needs no build, and it
                         is for tools/test_kernel_checks.py: the fixtures do
                         not follow the examples and their Checkers, so
                         tests/kernel/dune comes from --theories.

Usage:
  gen_kernel_checks.py (--theories DIR | --print-libraries DIR) [--out FILE]
      Write tests/kernel/dune (or FILE).

  gen_kernel_checks.py --check (--theories DIR | --print-libraries DIR)
                       [--dune FILE]
      Exit 0 when tests/kernel/dune (or FILE) is what write mode writes.
      Otherwise exit 1, naming each library of the union that no rule
      checks, each library that a rule checks and no example's Checker
      loads, each example with no assumptions rule, and a missing rule for
      the installed libraries; a file that differs only in other text
      fails with the command that regenerates it.  Nothing reads a target
      of tests/kernel/dune, so a missing rule drops its check and the
      build stays green: this is what notices.

  gen_kernel_checks.py --run --theories DIR
      Run every check of the list outside dune, over the compiled files in
      DIR: first the installed-libraries check alone (it runs its own
      checks side by side), then every other check, as many at once as
      there are CPUs this process may run on.  Print one line per check,
      and the output of each that fails.  Exit 1 naming each check that
      failed.

  gen_kernel_checks.py --installed --theories DIR NAME...
      The installed-libraries check alone, what its rule in
      tests/kernel/dune runs: `rocqchk -norec` of each installed library
      that the Checkers of the examples NAME load, as many at once as
      there are CPUs.  Print one line per library, and the output of each
      that fails.  Exit 1 naming each library that failed.
"""

import argparse
import concurrent.futures
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
DUNE_FILE = os.path.join(ROOT, "tests", "kernel", "dune")
DUNE_FILE_SHOWN = "tests/kernel/dune"

PREFIX = "LinuxProcessSemantics"
REPOSITORY = PREFIX + "."
# A library name, as Print Libraries prints it: two or more identifiers
# joined by dots.
NAME = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)+")
LOADED = "Loaded library files"
END = re.compile(r"^END PRINT-LIBRARIES", re.M)

# The paths that the rules of tests/kernel/dune give each command.
# tests/kernel is a dune project of its own (tests/kernel/dune-project), so
# %{project_root} there is tests/kernel; %{workspace_root} is the path to
# _build/default.
RULE_THEORIES = "%{workspace_root}/theories"
RULE_TOOLS = "%{workspace_root}/tools"

CHECKED = ".checked"
ASSUMPTIONS = ".assumptions"
INSTALLED = "installed" + CHECKED

HEADER = """\
; GENERATED by tools/gen_kernel_checks.py: do not edit.  Regenerate it when
; the examples or the libraries that their Checkers load change, from the
; repository root after `dune build`:
;
;   python3 tools/gen_kernel_checks.py --theories _build/default/theories
;
; After `dune build`, CI runs `gen_kernel_checks.py --check --theories
; _build/default/theories`, which fails when this file is not what the
; script writes from that build.  Nothing reads a target of this directory,
; so a missing rule would drop its check and the build would stay green.
;
; THE KERNEL CHECKS of the example proofs.  A plain `dune build` builds
; every target below, as it builds the stamps of tests/extraction/dune.
; Each target is an empty stamp that the rule writes after its check
; passes, so dune runs a check again only when one of its dependencies
; changed.  `gen_kernel_checks.py --run` runs the same commands outside
; dune; both take them from the script's checks(), so the two cannot
; differ.  In an action of this directory, %{workspace_root} is the path to
; _build/default, so %{workspace_root}/theories is the build tree's theories.
;
; ONE RULE PER LIBRARY of this repository that an example's Checker loads
; (the union of what `Print Libraries.` lists after `Require` of each
; Checker).  `rocqchk -norec L` loads L's closure with its checksums
; checked, and checks L's own segments, its opaque proofs among them; of
; each other library of the closure it reads only the `library` segment.
; Each run loads only L's own closure, so no library is checked with
; universe constraints from outside its own closure loaded.
;
; L's .vo and the rocqchk binary are the whole key of its rule, so L's
; check runs whenever L's .vo changes, and only then.  Measured on Rocq
; 9.2 and 9.3, a change of only a proof under Qed in
; theories/Examples/cp_ns/cp_ns_defs.v makes dune compile its four readers
; again, and their .vo change, so the library rules of all five run.  The
; cause in Rocq's .vo is not found.  A library that a change does not reach
; keeps its .vo, and its check does not run.
; `(sandbox none)`: rocqchk loads the closure from the build tree, and the
; rule names only L's .vo.  The closure is built before L's .vo, whose
; compile needs it, and rocqchk checks each library it loads against the
; digest that L's .vo records for it, so a closure file that is not the
; one L was compiled against fails the check; it never passes it.
;
; Dune 3.23 sandboxes every user rule and refuses `(sandbox none)`
; ("Starting from 3.23, user rules are sandboxed by default", dune's
; CHANGES.md; src/dune_rules/simple_rules.ml).  A sandbox holds only the
; declared deps, so rocqchk would find no closure there, and each rule
; would have to name every .vo of its closure, a list that this script
; would have to keep for each library.  So this directory is a dune
; project of its own, tests/kernel/dune-project, at dune language 3.22,
; whose user rules may run in the build directory.  The rest of the
; repository keeps 3.23.
;
; ONE RULE FOR THE INSTALLED LIBRARIES that the Checkers load (Stdlib,
; Corelib, stdpp, Flocq, ReadFile).  They live outside the workspace, and
; which of them load depends on the switch.  So `gen_kernel_checks.py
; --installed` finds them when it runs, from `Print Libraries.` after
; `Require` of each Checker, and runs `rocqchk -norec` on each.  dune
; cannot see those files, so the rule depends on (universe) and runs on
; every build.  Its command names the examples of this file, and it
; depends on each one's Checker.vo, so that it runs after their closures
; are built.  It reads only the Checkers it names: those are the ones its
; deps make dune build first, so it never reads an example that dune has
; not built, such as one added since this file was written.
;
; ONE ASSUMPTIONS RULE PER EXAMPLE with a Proof.v.  The rule's
; tools/check_assumptions.py compiles the example's Checker.v into a scratch
; directory, reads its two Print Assumptions blocks, and fails on an
; assumption that is not permitted.  Print Assumptions reads opaque proof
; bodies across the whole closure (vernac/assumptions.ml,
; `Global.force_proof`), and a change to an opaque proof of a library in
; the closure can leave every reader's .vo and the Checker.vo the same
; bytes.  So no file that the rule can name decides its result: it depends
; on (universe) and runs on every build.  It depends on the Checker.v and
; the Checker.vo, so that dune builds them first.
"""


class Failure(Exception):
    """A failure that ends the script with its message and exit status 1."""


def jobs():
    """The CPUs that this process may run on: its affinity where Python has
    one (Linux), else the machine's count, else 1."""
    if hasattr(os, "sched_getaffinity"):
        return len(os.sched_getaffinity(0))
    return os.cpu_count() or 1


def examples(root):
    """The sorted names of root/theories/Examples/<name>/ with a Proof.v."""
    directory = os.path.join(root, "theories", "Examples")
    return sorted(name for name in os.listdir(directory)
                  if os.path.isfile(os.path.join(directory, name, "Proof.v")))


def fixture_examples(directory):
    """The sorted names <name> of the fixtures DIRECTORY/<name>.txt.  They
    are the examples of --print-libraries, so that what it writes or checks
    depends on the fixtures alone."""
    try:
        files = os.listdir(directory)
    except OSError as e:
        raise Failure("cannot read %s: %s" % (directory, e.strerror))
    return sorted(f[:-len(".txt")] for f in files if f.endswith(".txt"))


def loaded_libraries(text):
    """The library names of one Print Libraries output, a fixture or rocq's
    stdout, in order and without duplicates: the names after `Loaded
    library files` and before the END line of a fixture."""
    start = text.find(LOADED)
    if start < 0:
        return []
    text = text[start + len(LOADED):]
    end = END.search(text)
    if end:
        text = text[:end.start()]
    return union([NAME.findall(text)])


def union(lists):
    """The names of LISTS, in order and without duplicates."""
    return list(dict.fromkeys(
        name for names_of_one in lists for name in names_of_one))


def repository(libraries):
    """The sorted libraries of this repository among LIBRARIES."""
    return sorted({lib for lib in libraries if lib.startswith(REPOSITORY)})


def installed(libraries):
    """The sorted installed libraries among LIBRARIES."""
    return sorted({lib for lib in libraries if not lib.startswith(REPOSITORY)})


def vo_path(library):
    """A/B/C.vo for the library LinuxProcessSemantics.A.B.C, relative to the
    directory of the theories."""
    if not library.startswith(REPOSITORY):
        raise ValueError("not a library of this repository: %s" % library)
    return "/".join(library[len(REPOSITORY):].split(".")) + ".vo"


def library_argv(theories, library):
    """The check of one library: what its rule runs, what --run runs, and
    what --installed runs for an installed one."""
    return ["rocqchk", "-silent", "-Q", theories, PREFIX, "-norec", library]


def checks(theories, tools, libraries, examples):
    """Every check of the list, as (target, argv), in the order that
    tests/kernel/dune holds them: one per library of this repository
    (LIBRARIES, sorted), the installed-libraries check of the EXAMPLES,
    then one per example (EXAMPLES, sorted).  THEORIES and TOOLS are the
    directories the commands name: RULE_THEORIES and RULE_TOOLS in the
    rules, the real directories for --run."""
    out = [(lib + CHECKED, library_argv(theories, lib))
           for lib in sorted(set(libraries))]
    out.append((INSTALLED, ["python3", tools + "/gen_kernel_checks.py",
                            "--installed", "--theories", theories]
                + sorted(examples)))
    out += [(name + ASSUMPTIONS,
             ["python3", tools + "/check_assumptions.py",
              "--theories", theories, name])
            for name in sorted(examples)]
    return out


# --- tests/kernel/dune --------------------------------------------------------

def deps(target, examples):
    """The dependencies of the rule of TARGET (see HEADER for why)."""
    if target == INSTALLED:
        return (["(universe)", RULE_TOOLS + "/gen_kernel_checks.py"]
                + ["%s/Examples/%s/Checker.vo" % (RULE_THEORIES, name)
                   for name in sorted(examples)]
                + ["(sandbox none)"])
    if target.endswith(ASSUMPTIONS):
        name = target[:-len(ASSUMPTIONS)]
        return ["(universe)",
                "%s/Examples/%s/Checker.v" % (RULE_THEORIES, name),
                "%s/Examples/%s/Checker.vo" % (RULE_THEORIES, name),
                RULE_TOOLS + "/check_assumptions.py",
                "(sandbox none)"]
    library = target[:-len(CHECKED)]
    return ["%s/%s" % (RULE_THEORIES, vo_path(library)), "%{bin:rocqchk}",
            "(sandbox none)"]


ATOM = re.compile(r'[^\s();"]+')


def atom(word):
    """WORD as a dune atom, or as a dune string when an atom cannot hold it."""
    if ATOM.fullmatch(word):
        return word
    return '"%s"' % word.replace("\\", "\\\\").replace('"', '\\"')


def fill(words, first, rest, width=80):
    """WORDS joined by spaces into lines of at most WIDTH columns where a
    word allows it: the first line starts with FIRST, the others with REST."""
    lines = [first + words[0]]
    for word in words[1:]:
        if len(lines[-1]) + 1 + len(word) <= width:
            lines[-1] += " " + word
        else:
            lines.append(rest + word)
    return lines


def render(libraries, examples):
    """The text of tests/kernel/dune for the repository LIBRARIES and the
    EXAMPLES."""
    rules = []
    for target, argv in checks(RULE_THEORIES, RULE_TOOLS, libraries, examples):
        lines = ["(rule", " (target %s)" % atom(target), " (deps"]
        lines += ["  " + dep for dep in deps(target, examples)]
        lines[-1] += ")"
        lines += [" (action", "  (progn"]
        lines += fill([atom(word) for word in argv], "   (run ", "    ")
        lines[-1] += ")"
        lines.append('   (write-file %{target} ""))))')
        rules.append("\n".join(lines) + "\n")
    return HEADER + "\n" + "\n".join(rules)


TOKEN = re.compile(r'\s+|;[^\n]*|(\()|(\))|"((?:[^"\\]|\\.)*)"|([^\s();"]+)',
                   re.S)
ESCAPE = re.compile(r"\\(.)", re.S)
ESCAPES = {"n": "\n", "t": "\t", "r": "\r"}


def parse_sexps(text):
    """The top-level s-expressions of a dune file: an atom or a string is a
    str, a list is a list."""
    stack = [[]]
    pos = 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            raise ValueError("cannot read the s-expression at offset %d" % pos)
        pos = m.end()
        if m.group(1):
            stack.append([])
        elif m.group(2):
            if len(stack) == 1:
                raise ValueError("unexpected ')' at offset %d" % m.start())
            form = stack.pop()
            stack[-1].append(form)
        elif m.group(3) is not None:
            stack[-1].append(ESCAPE.sub(
                lambda e: ESCAPES.get(e.group(1), e.group(1)), m.group(3)))
        elif m.group(4):
            stack[-1].append(m.group(4))
    if len(stack) != 1:
        raise ValueError("a '(' is not closed")
    return stack[0]


def find_run(expr):
    """The argv of the first (run ...) inside EXPR, or None."""
    if isinstance(expr, list) and expr:
        if expr[0] == "run":
            return expr[1:]
        for sub in expr:
            found = find_run(sub)
            if found is not None:
                return found
    return None


def rules_of(text):
    """The (target, argv) of each rule of a dune file's TEXT that has one
    target: the argv of the (run ...) inside its action, or None."""
    out = []
    for form in parse_sexps(text):
        if not (isinstance(form, list) and form and form[0] == "rule"):
            continue
        fields = {}
        for item in form[1:]:
            if isinstance(item, list) and item and isinstance(item[0], str):
                fields[item[0]] = item[1:]
        target = fields.get("target")
        if not (target and len(target) == 1 and isinstance(target[0], str)):
            continue
        out.append((target[0], find_run(fields.get("action") or [])))
    return out


def read_dune(path):
    """The (target, argv) of each rule that the dune file PATH holds."""
    with open(path, encoding="utf-8") as f:
        return rules_of(f.read())


def differences(text, libraries, examples):
    """What the dune file TEXT lacks or holds beyond the list, by name."""
    try:
        got = rules_of(text)
    except ValueError as e:
        return ["cannot read it as a dune file: %s" % e]
    want = dict(checks(RULE_THEORIES, RULE_TOOLS, libraries, examples))
    problems = []
    seen = {}
    for target, argv in got:
        seen.setdefault(target, []).append(argv)
    for target in sorted(seen):
        if len(seen[target]) > 1:
            problems.append("%d rules make %s" % (len(seen[target]), target))
    for lib in sorted(set(libraries)):
        if lib + CHECKED not in seen:
            problems.append("no rule checks the library %s, which an "
                            "example's Checker loads" % lib)
    if INSTALLED not in seen:
        problems.append("no rule checks the installed libraries (%s)"
                        % INSTALLED)
    for name in sorted(examples):
        if name + ASSUMPTIONS not in seen:
            problems.append("no assumptions rule for the example %s (%s)"
                            % (name, name + ASSUMPTIONS))
    for target in sorted(seen):
        if target in want:
            for argv in seen[target]:
                if argv != want[target]:
                    problems.append("the rule of %s runs %s, not %s" % (
                        target,
                        "nothing" if argv is None else " ".join(argv),
                        " ".join(want[target])))
        elif target.endswith(ASSUMPTIONS):
            problems.append("an assumptions rule for %s, which is no "
                            "example of the list"
                            % target[:-len(ASSUMPTIONS)])
        elif target.endswith(CHECKED):
            problems.append("a rule checks the library %s, which no "
                            "example's Checker loads" % target[:-len(CHECKED)])
        else:
            problems.append("a rule makes %s, which is no kernel check"
                            % target)
    return problems


# --- the libraries that the Checkers load -------------------------------------

def libraries_from_fixtures(directory, names):
    """The union of the libraries that DIRECTORY/<name>.txt lists, for each
    example of NAMES."""
    lists = []
    for name in names:
        path = os.path.join(directory, name + ".txt")
        try:
            with open(path, encoding="utf-8") as f:
                text = f.read()
        except OSError as e:
            raise Failure("cannot read %s: %s" % (path, e.strerror))
        begin = re.search(r"^BEGIN PRINT-LIBRARIES %s rc=(\d+)$"
                          % re.escape(name), text, re.M)
        if not begin:
            raise Failure("%s has no line `BEGIN PRINT-LIBRARIES %s rc=<n>`"
                          % (path, name))
        if begin.group(1) != "0":
            raise Failure("%s is the output of a rocq that failed (rc=%s)"
                          % (path, begin.group(1)))
        libraries = loaded_libraries(text)
        if not libraries:
            raise Failure("%s lists no library after `%s`" % (path, LOADED))
        lists.append(libraries)
    return union(lists)


def libraries_from_build(theories, names):
    """The union of the libraries that each example's Checker loads, from
    `Print Libraries.` of the compiled files in THEORIES."""
    if not os.path.isdir(theories):
        raise Failure("no such directory: %s; run dune build first"
                      % theories)
    with tempfile.TemporaryDirectory() as tmp:
        def one(name):
            # rocq c requires the output file to have the source's base name.
            stem = "Libraries_" + name
            source = os.path.join(tmp, stem + ".v")
            with open(source, "w", encoding="utf-8") as f:
                f.write("From %s.Examples.%s Require Checker.\n"
                        "Print Libraries.\n" % (PREFIX, name))
            try:
                return subprocess.run(
                    ["rocq", "c", "-Q", theories, PREFIX,
                     "-o", os.path.join(tmp, stem + ".vo"), source],
                    capture_output=True, text=True, errors="replace")
            except OSError as e:
                return e

        with concurrent.futures.ThreadPoolExecutor(jobs()) as pool:
            results = list(pool.map(one, names))
    lists = []
    errors = []
    for name, r in zip(names, results):
        if isinstance(r, OSError):
            errors.append("cannot run rocq for %s: %s" % (name, r))
            continue
        if r.returncode != 0:
            errors.append("rocq failed on the Print Libraries of %s's "
                          "Checker:\n%s%s" % (name, r.stdout, r.stderr))
            continue
        libraries = loaded_libraries(r.stdout)
        if not libraries:
            errors.append("the Print Libraries of %s's Checker lists no "
                          "library:\n%s" % (name, r.stdout))
        lists.append(libraries)
    if errors:
        raise Failure("\n".join(errors))
    return union(lists)


# --- running the checks -------------------------------------------------------

def run_checks(pairs):
    """Run each (name, argv) of PAIRS, as many at once as there are CPUs.
    Print one line per check, as each ends, and the output of each that
    fails.  Return the names of the failed checks, in the order of PAIRS."""
    def one(pair):
        name, argv = pair
        try:
            r = subprocess.run(argv, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True,
                               errors="replace")
        except OSError as e:
            return name, "cannot run %s: %s" % (argv[0], e), str(e) + "\n"
        if r.returncode == 0:
            return name, None, r.stdout
        if r.returncode < 0:
            return name, "killed by signal %d" % -r.returncode, r.stdout
        return name, "exit %d" % r.returncode, r.stdout

    failed = set()
    with concurrent.futures.ThreadPoolExecutor(jobs()) as pool:
        for future in concurrent.futures.as_completed(
                [pool.submit(one, pair) for pair in pairs]):
            name, why, output = future.result()
            if why is None:
                print("ok   %s" % name, flush=True)
                continue
            failed.add(name)
            print("FAIL %s (%s)" % (name, why))
            sys.stdout.write(output)
            if output and not output.endswith("\n"):
                sys.stdout.write("\n")
            sys.stdout.flush()
    return [name for name, _ in pairs if name in failed]


def fail_naming(failed, total, what):
    sys.stdout.flush()
    sys.exit("gen_kernel_checks.py: %d of %d %s failed: %s"
             % (len(failed), total, what, " ".join(failed)))


def run(theories, names):
    pairs = checks(theories, HERE, repository(
        libraries_from_build(theories, names)), names)
    # The installed-libraries check runs its own checks side by side, so it
    # runs alone, before the others.
    failed = run_checks([p for p in pairs if p[0] == INSTALLED])
    failed += run_checks([p for p in pairs if p[0] != INSTALLED])
    if failed:
        fail_naming(failed, len(pairs), "checks")
    print("gen_kernel_checks.py: all %d checks passed" % len(pairs))


def run_installed(theories, names):
    libraries = installed(libraries_from_build(theories, names))
    if not libraries:
        raise Failure("the examples' Checkers load no installed library; "
                      "Print Libraries was not read right")
    pairs = [(lib, library_argv(theories, lib)) for lib in libraries]
    failed = run_checks(pairs)
    if failed:
        fail_naming(failed, len(pairs), "installed libraries")
    print("gen_kernel_checks.py: all %d installed libraries checked"
          % len(pairs))


# --- the command line ---------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(
        description="The kernel checks of the example proofs: write or "
                    "check tests/kernel/dune, or run the checks outside "
                    "dune.  See the docstring.")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true",
                      help="exit 1 unless the dune file is what write mode "
                           "writes, naming each library, example or rule "
                           "that differs")
    mode.add_argument("--run", action="store_true",
                      help="run every check outside dune (needs --theories)")
    mode.add_argument("--installed", action="store_true",
                      help="check the installed libraries that the "
                           "Checkers of the examples NAME load (needs "
                           "--theories)")
    source = ap.add_mutually_exclusive_group(required=True)
    source.add_argument("--theories", metavar="DIR",
                        help="the build directory of the theories, such as "
                             "_build/default/theories")
    source.add_argument("--print-libraries", metavar="DIR",
                        help="for the tests: a directory of Print Libraries "
                             "fixtures, <name>.txt for each example <name>")
    ap.add_argument("--out", metavar="FILE",
                    help="write mode: the file to write (default: %s)"
                         % DUNE_FILE_SHOWN)
    ap.add_argument("--dune", metavar="FILE",
                    help="--check: the file to check (default: %s)"
                         % DUNE_FILE_SHOWN)
    ap.add_argument("names", nargs="*", metavar="NAME",
                    help="--installed: the examples whose Checkers it reads")
    args = ap.parse_args()

    if (args.run or args.installed) and not args.theories:
        ap.error("--run and --installed need --theories")
    if args.installed and not args.names:
        ap.error("--installed needs the examples whose Checkers it reads")
    if args.names and not args.installed:
        ap.error("only --installed takes example names")
    if args.out and args.check:
        ap.error("--check takes --dune, not --out")
    if args.out and (args.run or args.installed):
        ap.error("--run and --installed take no --out")
    if args.dune and not args.check:
        ap.error("--dune goes with --check")

    try:
        if args.installed:
            run_installed(args.theories, args.names)
            return
        if args.print_libraries:
            names = fixture_examples(args.print_libraries)
            none = "no fixture <name>.txt in %s" % args.print_libraries
        else:
            names = examples(ROOT)
            none = ("no example with a Proof.v under %s"
                    % os.path.join(ROOT, "theories", "Examples"))
        if not names:
            raise Failure(none)
        if args.run:
            run(args.theories, names)
            return
        if args.theories:
            libraries = repository(libraries_from_build(args.theories, names))
            regenerate = "--theories " + args.theories
        else:
            libraries = repository(libraries_from_fixtures(
                args.print_libraries, names))
            regenerate = "--print-libraries " + args.print_libraries
        if not libraries:
            raise Failure("the examples' Checkers load no library of this "
                          "repository; Print Libraries was not read right")
        text = render(libraries, names)
        counts = ("%d library rules, the installed-libraries rule and %d "
                  "assumptions rules" % (len(libraries), len(names)))
        if args.check:
            path = args.dune or DUNE_FILE
            shown = args.dune or DUNE_FILE_SHOWN
            try:
                with open(path, encoding="utf-8") as f:
                    got = f.read()
            except OSError as e:
                raise Failure("cannot read %s: %s; write it with: python3 "
                              "tools/gen_kernel_checks.py %s"
                              % (shown, e.strerror, regenerate))
            if got == text:
                print("gen_kernel_checks.py: %s holds the %s" % (shown, counts))
                return
            for problem in differences(got, libraries, names):
                print("gen_kernel_checks.py: %s: %s" % (shown, problem),
                      file=sys.stderr)
            raise Failure(
                "%s is not what write mode writes; regenerate it with: "
                "python3 tools/gen_kernel_checks.py %s%s"
                % (shown, regenerate,
                   " --out " + args.dune if args.dune else ""))
        out = args.out or DUNE_FILE
        os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
        with open(out, "w", encoding="utf-8") as f:
            f.write(text)
        print("gen_kernel_checks.py: wrote %s: %s"
              % (args.out or DUNE_FILE_SHOWN, counts))
    except (Failure, OSError) as e:
        sys.stdout.flush()
        sys.exit("gen_kernel_checks.py: %s" % e)


if __name__ == "__main__":
    main()
