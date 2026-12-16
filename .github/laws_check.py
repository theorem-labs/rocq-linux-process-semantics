#!/usr/bin/env python3
"""Check the assumptions of the clock laws, the interface-set laws and
their controls.

Run from the repository root after `dune build`.  Compile
.github/LawsAssumptions.v against the built tree, read its Print
Assumptions blocks, and fail unless there is one block for each lemma in
LAWS, in that order, and every assumption is one that
.github/check_assumptions.py permits.  Prints each lemma's assumptions.
"""

import os
import re
import subprocess
import sys
import tempfile

from check_assumptions import BUILD, assumptions, permitted

SOURCE = os.path.join(".github", "LawsAssumptions.v")
BLOCK = re.compile(
    r"<(\w+)>\s*<PrintAssumptions>\s*(.*?)\s*</PrintAssumptions>", re.S)
# Listed here as well as in SOURCE, so that a block dropped from SOURCE
# fails the check instead of leaving its lemma unaudited.
LAWS = (
    "clock_age_law", "clock_spin_law", "clock_step_law",
    "star_init_clock_bound", "init_config_ages",
    "gettime_age_law", "gettime_spin_law", "wait_bound_law", "wait_reset_law",
    "ctl_age_law_fails", "ctl_spin_law_fails", "ctl_bound_law_fails",
    "ctl_reset_law_fails", "epoll_pwait_never_zero",
    "nl_dump_law", "nl_send_queues_dump", "siocgifindex_law",
    "siocgifindex_lo_unchanged", "valid_input_siocgifindex_lo_unchanged",
    "netlink_socket_law", "dev_valid_name_127_0_0_1",
    "siocgifindex_finds_127_0_0_1",
    "ctl_dump_law_fails", "ctl_siocgif_law_fails", "ctl_socket_law_fails",
    "ctl_lo_launch_refused", "ctl_dev_valid_name_slash",
)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        out = subprocess.run(
            ["rocq", "c", "-Q", BUILD, "LinuxProcessSemantics",
             "-o", os.path.join(tmp, "LawsAssumptions.vo"), SOURCE],
            capture_output=True, text=True)
    if out.returncode != 0:
        sys.exit("rocq failed on %s:\n%s" % (SOURCE, out.stderr))
    blocks = BLOCK.findall(out.stdout)
    names = tuple(name for name, _ in blocks)
    errors = []
    if names != LAWS:
        errors.append("%s: expected blocks %s, found %s"
                      % (SOURCE, ", ".join(LAWS), ", ".join(names)))
    for name, block in blocks:
        found = assumptions(block)
        refused = [a for a in found if not permitted(a)]
        print("%s: %d assumptions, %s" % (
            name, len(found), "FAIL" if refused else "all permitted"))
        for a in found:
            print("  %s" % a)
        errors += ["%s: assumption not permitted: %s" % (name, a)
                   for a in refused]
    for e in errors:
        print(e)
    print("laws: %d of %d blocks, %s"
          % (len(blocks), len(LAWS), "FAIL" if errors else "ok"))
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
