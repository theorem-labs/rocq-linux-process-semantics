#!/usr/bin/env python3
"""INFRA-5568 measurement only, on a draft pull request that never merges.

For each example with a Proof.v, list every library its Checker loads
(`Print Libraries.` after `Require` of the Checker), then run
`rocqchk -norec <library>` once for each library of the union of those
lists, as many at once as there are CPUs, and print the time of each.
Then time `rocq c` of each Checker.v (the Print Assumptions part).

Every line it prints starts with MEASURE, LIBS or NOREC.
"""
import concurrent.futures
import os
import re
import subprocess
import tempfile
import time

BUILD = os.path.join("_build", "default", "theories")
NAME = re.compile(r"^[A-Za-z_][\w']*(\.[A-Za-z_][\w']*)+$")


def say(*a):
    print(*a, flush=True)


def examples():
    return sorted(d for d in os.listdir(os.path.join("theories", "Examples"))
                  if os.path.exists(os.path.join("theories", "Examples", d, "Proof.v")))


def libraries(ex, tmp):
    stem = "L_%s" % ex
    src = os.path.join(tmp, stem + ".v")
    with open(src, "w") as f:
        f.write("From LinuxProcessSemantics.Examples.%s Require Checker.\nPrint Libraries.\n" % ex)
    r = subprocess.run(["rocq", "c", "-Q", BUILD, "LinuxProcessSemantics",
                        "-o", os.path.join(tmp, stem + ".vo"), src],
                       capture_output=True, text=True)
    if r.returncode:
        say("MEASURE libs %s failed: %s" % (ex, r.stderr[-1500:].replace("\n", " | ")))
        return []
    text = r.stdout
    i = text.find("Loaded library files")
    if i >= 0:
        text = text[i:]
    names = []
    for tok in text.split():
        tok = tok.strip(",")
        if NAME.match(tok) and tok not in names:
            names.append(tok)
    if not names:
        say("MEASURE libs %s: none parsed from: %s" % (ex, r.stdout[:1500].replace("\n", " | ")))
    return names


def main():
    say("MEASURE cpus=%d" % len(os.sched_getaffinity(0)))
    exs = examples()
    per = {}
    with tempfile.TemporaryDirectory() as tmp:
        for ex in exs:
            per[ex] = libraries(ex, tmp)
            say("LIBS %s n=%d %s" % (ex, len(per[ex]), " ".join(per[ex])))
    union = sorted({lib for libs in per.values() for lib in libs})
    ours = [lib for lib in union if lib.startswith("LinuxProcessSemantics.")]
    say("MEASURE union=%d ours=%d external=%d" % (len(union), len(ours), len(union) - len(ours)))
    deadline = time.monotonic() + 150 * 60

    def one(lib):
        if time.monotonic() > deadline:
            return lib, -2, 0.0
        t = time.monotonic()
        r = subprocess.run(["rocqchk", "-silent", "-Q", BUILD, "LinuxProcessSemantics",
                            "-norec", lib], capture_output=True, text=True)
        if r.returncode:
            say("MEASURE norec %s failed: %s" % (lib, (r.stdout + r.stderr)[-800:].replace("\n", " | ")))
        return lib, r.returncode, time.monotonic() - t

    t0 = time.monotonic()
    total = {"ours": 0.0, "external": 0.0}
    with concurrent.futures.ThreadPoolExecutor(len(os.sched_getaffinity(0))) as pool:
        for lib, rc, s in pool.map(one, union):
            kind = "ours" if lib.startswith("LinuxProcessSemantics.") else "external"
            total[kind] += s
            say("NOREC %s rc=%d s=%.2f" % (lib, rc, s))
    say("MEASURE norec wall=%.1fs ours_sum=%.1fs external_sum=%.1fs"
        % (time.monotonic() - t0, total["ours"], total["external"]))
    with tempfile.TemporaryDirectory() as tmp:
        for ex in exs:
            checker = os.path.join(BUILD, "Examples", ex, "Checker.v")
            os.makedirs(os.path.join(tmp, ex))
            t = time.monotonic()
            r = subprocess.run(["rocq", "c", "-Q", BUILD, "LinuxProcessSemantics",
                                "-o", os.path.join(tmp, ex, "Checker.vo"), checker],
                               capture_output=True, text=True)
            say("MEASURE assumptions %s rc=%d rocq_c=%.1fs" % (ex, r.returncode, time.monotonic() - t))


if __name__ == "__main__":
    main()
