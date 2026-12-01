#!/usr/bin/env python3
"""Check the assumptions of one example proof.

    python3 tools/check_assumptions.py --theories DIR NAME

DIR is the build directory of the theories: _build/default/theories from
the repository root after `dune build`, or %{workspace_root}/theories in the
rule NAME.assumptions of tests/kernel/dune, which runs this script for each
theories/Examples/<name>/ that has a Proof.v, on every build.  Compile the
Checker.v that dune generated for NAME, DIR/Examples/NAME/Checker.v, into a
scratch directory, read the output of its two Print Assumptions blocks, and
fail if an assumption is not permitted.  Print `NAME: ok` or `NAME: FAIL`
and each error.

The Checker is compiled again because only its compile prints the blocks,
and dune's compile of it keeps no copy of what it printed.  One example per
call: each is a rule of its own, so dune runs them side by side and a
failure names its example.

No rocqchk here.  The rules that tools/gen_kernel_checks.py writes into
tests/kernel/dune recheck the compiled proofs: one `rocqchk -norec` run for
each library that an example's Checker loads, and one over the installed
libraries.  Each run loads only its own library's closure: one run over
several closures would check a library with universe constraints from
outside its own closure loaded.

Permitted: functional_extensionality_dep and the primitives of the
PrimInt63, PrimString and PrimArray modules.
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile

PERMITTED_MODULES = ("PrimInt63", "PrimString", "PrimArray")
PERMITTED_NAMES = ("functional_extensionality_dep",)
BLOCK = re.compile(r"<PrintAssumptions>\s*(.*?)\s*</PrintAssumptions>", re.S)


def permitted(name):
    parts = name.split(".")
    return parts[-1] in PERMITTED_NAMES or any(
        m in parts[:-1] for m in PERMITTED_MODULES)


def assumptions(text):
    """Return the assumption names in one Print Assumptions output."""
    names = []
    for line in text.splitlines():
        line = line.strip()
        if not line or line == "Closed under the global context":
            continue
        if line.endswith(":") and " " not in line.rstrip(":"):
            continue  # a section header, for example "Axioms:"
        if " : " in line:
            names.append(line.split(" : ", 1)[0].strip())
        elif not line.startswith(("Axioms", "Section Variables")):
            names.append(line)
    return names


def check(theories, name, tmp):
    checker = os.path.join(theories, "Examples", name, "Checker.v")
    if not os.path.exists(checker):
        return ["%s does not exist; run dune build first" % checker]
    # rocq c requires the output file to have the source's base name.
    vo = os.path.join(tmp, "Checker.vo")
    out = subprocess.run(
        ["rocq", "c", "-Q", theories, "LinuxProcessSemantics",
         "-o", vo, checker],
        capture_output=True, text=True)
    if out.returncode != 0:
        return ["rocq failed on %s:\n%s" % (checker, out.stderr)]
    blocks = BLOCK.findall(out.stdout)
    if len(blocks) != 2:
        return ["%s: expected 2 Print Assumptions blocks, found %d"
                % (checker, len(blocks))]
    errors = []
    for block in blocks:
        for a in assumptions(block):
            if not permitted(a):
                errors.append("%s: assumption not permitted: %s" % (name, a))
    return errors


def main():
    ap = argparse.ArgumentParser(
        description="Check the assumptions of one example proof: compile "
                    "its generated Checker.v and fail on an assumption "
                    "that is not permitted.")
    ap.add_argument("--theories", required=True, metavar="DIR",
                    help="the build directory of the theories, such as "
                         "_build/default/theories")
    ap.add_argument("name", metavar="NAME",
                    help="the example, a directory of theories/Examples/ "
                         "with a Proof.v")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        errors = check(args.theories, args.name, tmp)
    print("%s: %s" % (args.name, "ok" if not errors else "FAIL"))
    for e in errors:
        print(e)
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
