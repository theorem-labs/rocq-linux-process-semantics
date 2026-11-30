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
    dune = os.environ.get("DUNE", "dune")
    bdir = "/tmp/infra5568-cold"
    trace = "/tmp/infra5568-trace.json"
    env = dict(os.environ, DUNE_CACHE="disabled")
    t0 = time.monotonic()
    try:
        r = subprocess.run([dune, "build", "--build-dir", bdir, "--display", "quiet",
                            "--trace-file", trace], env=env, capture_output=True,
                           text=True, timeout=100 * 60)
        rc = r.returncode
        if rc:
            say("MEASURE cold stderr tail: " + r.stderr[-2000:].replace("\n", " | "))
    except subprocess.TimeoutExpired:
        rc = -9
    say("MEASURE cold build rc=%s wall=%.1fs" % (rc, time.monotonic() - t0))
    try:
        with open(trace) as f:
            text = f.read().strip()
        if not text.endswith("]"):
            text = text.rstrip(",") + "]"
        events = json.loads(text)
    except Exception as e:  # noqa: BLE001 - measurement only
        say("MEASURE cold trace unreadable: %r" % e)
        return
    if isinstance(events, dict):
        events = events.get("traceEvents", [])
    xs = [e for e in events if isinstance(e, dict) and e.get("ph") == "X" and "dur" in e]
    if not xs:
        say("MEASURE cold trace has no complete events; first: %s" % json.dumps(events[:3])[:1500])
        return
    base = min(e["ts"] for e in xs)
    say("MEASURE cold trace events=%d sum_dur=%.1fs" % (len(xs), sum(e["dur"] for e in xs) / 1e6))
    for e in sorted(xs, key=lambda e: e["ts"]):
        if e["dur"] < 0.5e6:
            continue
        args = e.get("args") or {}
        pa = args.get("process_args") or []
        tail = " ".join(str(x) for x in pa[-3:])
        say("TRACE start=%.1f dur=%.1f name=%s tail=%s"
            % ((e["ts"] - base) / 1e6, e["dur"] / 1e6, e.get("name"), tail[-240:]))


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
