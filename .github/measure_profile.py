#!/usr/bin/env python3
"""INFRA-5568 measurement only.  Called at the end of .github/check_assumptions.py
on a draft pull request that is never merged.

1. rocqchk -norec of each library of the theory, as many at once as there
   are CPUs: the time of each, and the total wall time.
2. A cold `dune build` of the whole tree in a build directory of its own,
   with dune's cache off and a trace: the wall time, and each process of the
   trace that ran 2 seconds or more (start, duration, target).

Every line it prints starts with MEASURE, NOREC or TRACE.
"""
import concurrent.futures
import json
import os
import subprocess
import sys
import time

BUILD = os.path.join("_build", "default", "theories")


def say(*a):
    print(*a, flush=True)


def norec():
    libs = []
    for root, _, files in os.walk(BUILD):
        for f in files:
            if f.endswith(".vo"):
                rel = os.path.relpath(os.path.join(root, f[:-3]), BUILD)
                libs.append("LinuxProcessSemantics." + rel.replace(os.sep, "."))
    say("MEASURE norec libraries=%d" % len(libs))
    deadline = time.monotonic() + 30 * 60

    def one(lib):
        if time.monotonic() > deadline:
            return lib, -2, 0.0
        t = time.monotonic()
        r = subprocess.run(["rocqchk", "-silent", "-Q", BUILD, "LinuxProcessSemantics",
                            "-norec", lib], capture_output=True, text=True)
        return lib, r.returncode, time.monotonic() - t

    t0 = time.monotonic()
    total = 0.0
    with concurrent.futures.ThreadPoolExecutor(len(os.sched_getaffinity(0))) as pool:
        for lib, rc, s in pool.map(one, libs):
            total += s
            say("NOREC %s rc=%d s=%.1f" % (lib, rc, s))
    say("MEASURE norec wall=%.1fs sum=%.1fs" % (time.monotonic() - t0, total))


def cold():
    """A cold dune build in a build directory of its own, with dune's cache
    off, through a wrapper `rocq` that logs each process's start, end, exit
    status, subcommand and last argument."""
    import shutil
    dune = os.environ.get("DUNE", "dune")
    real = shutil.which("rocq")
    bdir = "/tmp/infra5568-cold"
    shim = "/tmp/infra5568-shim"
    times = "/tmp/infra5568-times.log"
    os.makedirs(shim, exist_ok=True)
    with open(os.path.join(shim, "rocq"), "w") as f:
        f.write('#!/bin/sh\ns=$(date +%%s.%%N)\n"%s" "$@"\nrc=$?\ne=$(date +%%s.%%N)\n'
                'last=""; for a in "$@"; do last="$a"; done\n'
                'printf "%%s %%s %%s %%s %%s\\n" "$s" "$e" "$rc" "$1" "$last" >> %s\nexit $rc\n'
                % (real, times))
    os.chmod(os.path.join(shim, "rocq"), 0o755)
    env = dict(os.environ, DUNE_CACHE="disabled",
               PATH=shim + os.pathsep + os.environ.get("PATH", ""))
    say("MEASURE cold real rocq=%s" % real)
    t0 = time.monotonic()
    w0 = time.time()
    try:
        r = subprocess.run([dune, "build", "--build-dir", bdir, "--display", "quiet"],
                           env=env, capture_output=True, text=True, timeout=100 * 60)
        rc = r.returncode
        if rc:
            say("MEASURE cold stderr tail: " + r.stderr[-2000:].replace("\n", " | "))
    except subprocess.TimeoutExpired:
        rc = -9
    say("MEASURE cold build rc=%s wall=%.1fs" % (rc, time.monotonic() - t0))
    try:
        with open(times) as f:
            lines = f.read().splitlines()
    except OSError as e:
        say("MEASURE cold no times: %r" % e)
        return
    total = 0.0
    for line in lines:
        parts = line.split(" ", 4)
        if len(parts) < 5:
            continue
        s, e, prc, sub, last = parts
        try:
            s, e = float(s), float(e)
        except ValueError:
            continue
        total += e - s
        say("TIME start=%.1f dur=%.1f rc=%s sub=%s last=%s"
            % (s - w0, e - s, prc, sub, last[-200:]))
    say("MEASURE cold processes=%d sum=%.1fs" % (len(lines), total))


def main():
    say("MEASURE cpus=%d" % len(os.sched_getaffinity(0)))
    try:
        with open("/proc/cpuinfo") as f:
            for line in f:
                if line.startswith("model name"):
                    say("MEASURE cpu " + line.split(":", 1)[1].strip())
                    break
    except OSError:
        pass
    if os.environ.get("INFRA5568_NOREC"):
        t = time.monotonic()
        norec()
        say("MEASURE norec part=%.1fs" % (time.monotonic() - t))
    t = time.monotonic()
    cold()
    say("MEASURE cold part=%.1fs" % (time.monotonic() - t))


if __name__ == "__main__":
    main()
