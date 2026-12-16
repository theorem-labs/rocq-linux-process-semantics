#!/usr/bin/env python3
"""Capture the NETLINK_ROUTE dumps musl reads, and `ip`'s view of the same
interfaces, on the Linux kernel this program runs on.

The dumps are taken exactly as musl 1.2.5 takes them (src/network/netlink.c,
__netlink_enumerate and __rtnetlink_enumerate): one socket(AF_NETLINK,
SOCK_RAW|SOCK_CLOEXEC, NETLINK_ROUTE); a 20-byte request (struct nlmsghdr
plus struct rtgenmsg, zeroed, nlmsg_flags NLM_F_DUMP|NLM_F_REQUEST) sent with
send(fd, req, 20, 0); then recv(fd, buf, 8192, MSG_DONTWAIT) until a datagram
holds NLMSG_DONE or NLMSG_ERROR.  getifaddrs asks RTM_GETLINK (seq 1) and then
RTM_GETADDR (seq 2), both AF_UNSPEC, on one socket; if_nameindex asks the same
RTM_GETLINK and then RTM_GETADDR for AF_INET.  Every datagram is kept as the
kernel wrote it.

The known answer is `ip -j link` and `ip -j addr` (iproute2), read through a
different program from the same kernel.  SIOCGIFINDEX is asked for every
interface name, for one alias spelling and for one absent name, through the
socket musl's if_nametoindex uses (AF_UNIX, SOCK_DGRAM).

The program refuses to run under gVisor, whose netlink is its own and not
Linux's: a known answer taken there says nothing about the kernel the model
describes.  It writes one JSON object on standard output.
"""

import fcntl
import json
import platform
import shutil
import socket
import struct
import subprocess
import sys

AF_NETLINK = 16
NETLINK_ROUTE = 0
RTM_GETLINK = 18
RTM_GETADDR = 22
NLM_F_REQUEST = 0x1
NLM_F_DUMP = 0x300
NLMSG_ERROR = 2
NLMSG_DONE = 3
MSG_DONTWAIT = 0x40
SIOCGIFINDEX = 0x8933
RECV_SIZE = 8192


def read_text(path):
    try:
        with open(path) as f:
            return f.read()
    except OSError as e:
        return "unreadable: %s" % e


def run(argv):
    try:
        out = subprocess.run(argv, capture_output=True, text=True)
    except OSError as e:
        return {"argv": argv, "error": str(e)}
    return {"argv": argv, "rc": out.returncode, "stdout": out.stdout,
            "stderr": out.stderr}


def gvisor_evidence(uname_release, proc_version, dmesg):
    """The lines that say the kernel is gVisor's Sentry, or []."""
    found = []
    if "gvisor" in uname_release.lower():
        found.append("uname -r: %s" % uname_release)
    # gVisor reports this build line for every version it emulates.
    if "Sun Jan 10 15:06:54 PST 2016" in proc_version:
        found.append("/proc/version: %s" % proc_version.strip())
    for line in dmesg.splitlines():
        if "gvisor" in line.lower():
            found.append("dmesg: %s" % line)
    return found


def request(msg_type, seq, family):
    # struct nlmsghdr { u32 len; u16 type; u16 flags; u32 seq; u32 pid; }
    # then struct rtgenmsg { u8 family; } and three bytes of padding: musl
    # zeroes the whole 20-byte request and sets these five fields.
    return (struct.pack("<IHHII", 20, msg_type, NLM_F_DUMP | NLM_F_REQUEST,
                        seq, 0)
            + bytes([family, 0, 0, 0]))


def ends_dump(dgram):
    """musl's walk of one datagram: NLMSG_OK only asks for 16 more bytes,
    NLMSG_NEXT steps by the aligned nlmsg_len."""
    off = 0
    while len(dgram) - off >= 16:
        length, msg_type = struct.unpack_from("<IH", dgram, off)
        if msg_type in (NLMSG_DONE, NLMSG_ERROR):
            return True
        if length < 16:
            return True
        off += (length + 3) & ~3
    return False


def dump(sock, msg_type, seq, family):
    req = request(msg_type, seq, family)
    rec = {"type": msg_type, "seq": seq, "family": family,
           "request": req.hex(), "datagrams": []}
    try:
        rec["sent"] = sock.send(req)
    except OSError as e:
        rec["send_errno"] = e.errno
        return rec
    while True:
        try:
            d = sock.recv(RECV_SIZE, MSG_DONTWAIT)
        except OSError as e:
            rec["recv_errno"] = e.errno
            return rec
        rec["datagrams"].append(d.hex())
        if not d or ends_dump(d):
            return rec


def enumerate_dumps(name, addr_family):
    sock = socket.socket(AF_NETLINK, socket.SOCK_RAW | socket.SOCK_CLOEXEC,
                         NETLINK_ROUTE)
    try:
        link = dump(sock, RTM_GETLINK, 1, socket.AF_UNSPEC)
        addr = dump(sock, RTM_GETADDR, 2, addr_family)
    finally:
        sock.close()
    return {"name": name, "dumps": [link, addr]}


def siocgifindex(names):
    sock = socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM | socket.SOCK_CLOEXEC)
    out = []
    try:
        for n in names:
            raw = n.encode()
            ifr = struct.pack("16s24x", raw)
            try:
                r = fcntl.ioctl(sock, SIOCGIFINDEX, ifr)
                out.append({"name": n, "index": struct.unpack_from("<i", r, 16)[0]})
            except OSError as e:
                out.append({"name": n, "errno": e.errno})
    finally:
        sock.close()
    return out


def main(argv):
    allow_gvisor = "--allow-gvisor" in argv
    uname = platform.uname()
    proc_version = read_text("/proc/version")
    dmesg = run(["dmesg"])
    evidence = gvisor_evidence(uname.release, proc_version,
                               dmesg.get("stdout", ""))
    if evidence and not allow_gvisor:
        sys.stderr.write("capture.py: this kernel is gVisor, not Linux:\n  %s\n"
                         % "\n  ".join(evidence))
        return 2
    ip = shutil.which("ip")
    if ip is None:
        sys.stderr.write("capture.py: no `ip` on PATH (iproute2)\n")
        return 2
    ip_link = run([ip, "-j", "link"])
    ip_addr = run([ip, "-j", "addr"])
    if ip_link.get("rc") != 0 or ip_addr.get("rc") != 0:
        sys.stderr.write("capture.py: ip -j failed: %s %s\n"
                         % (ip_link.get("stderr"), ip_addr.get("stderr")))
        return 2
    links = json.loads(ip_link["stdout"])
    names = [l["ifname"] for l in links]
    altnames = [a for l in links for a in l.get("altnames", [])]
    # A name of IFNAMSIZ-1 bytes with one more byte after it: dev_ioctl
    # writes the NUL over the sixteenth byte, so the kernel finds the
    # fifteen-byte name.
    cut = [n + "p" for n in names if len(n.encode()) == 15]
    probes = names + altnames + cut + [names[0] + ":1", "nosuchif0"]
    record = {
        "uname": {"system": uname.system, "release": uname.release,
                  "version": uname.version, "machine": uname.machine},
        "proc_version": proc_version.strip(),
        "dmesg_head": dmesg.get("stdout", "").splitlines()[:5],
        "dmesg_rc": dmesg.get("rc"),
        "gvisor_evidence": evidence,
        "ip_version": run([ip, "-V"]).get("stdout", "").strip(),
        "ip_link": links,
        "ip_addr": json.loads(ip_addr["stdout"]),
        "getifaddrs": enumerate_dumps("getifaddrs", socket.AF_UNSPEC),
        "if_nameindex": enumerate_dumps("if_nameindex", socket.AF_INET),
        "siocgifindex": siocgifindex(probes),
    }
    json.dump(record, sys.stdout, indent=1, sort_keys=True)
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
