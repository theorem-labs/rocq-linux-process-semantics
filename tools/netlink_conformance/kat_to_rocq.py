#!/usr/bin/env python3
"""Write the Rocq known-answer check of one netlink capture.

    kat_to_rocq.py CAPTURE.json --out FILE.v [--control]

CAPTURE.json is what capture.py wrote on a real kernel.  The Rocq file
states the interface list `ip -j link` and `ip -j addr` report as LPS
interfaces (State.Iface), the captured requests and datagrams as bytes,
and proves by computation, with tests/NetlinkKat.v:

  - each of the four dumps parses as the model's answer for that list
    (NetlinkKat.nl_kat_dump ... = true);
  - SIOCGIFINDEX of every probed name is what the kernel answered.

With --control the file is the negative: the first IFA_LOCAL address in
getifaddrs' RTM_GETADDR dump has its last byte changed, and the file
proves that this dump no longer parses as the model's answer (= false).
The file compiles exactly when the claim holds.
"""

import argparse
import hashlib
import json
import struct
import sys

# include/uapi/linux/if.h
IFF = {
    "UP": 0x1, "BROADCAST": 0x2, "DEBUG": 0x4, "LOOPBACK": 0x8,
    "POINTOPOINT": 0x10, "NOTRAILERS": 0x20, "NOARP": 0x80, "PROMISC": 0x100,
    "ALLMULTI": 0x200, "MASTER": 0x400, "SLAVE": 0x800, "MULTICAST": 0x1000,
    "PORTSEL": 0x2000, "AUTOMEDIA": 0x4000, "DYNAMIC": 0x8000,
    "LOWER_UP": 0x10000, "DORMANT": 0x20000, "ECHO": 0x40000,
}
IFF_RUNNING = 0x40

# include/uapi/linux/if_arp.h, under iproute2's names (lib/ll_types.c)
ARPHRD = {
    "ether": 1, "loopback": 772, "none": 0xFFFE, "void": 0xFFFF,
    "ipip": 768, "tunnel6": 769, "sit": 776, "gre": 778,
}

# include/uapi/linux/if_addr.h: the low byte of ifa_flags, under
# iproute2's JSON keys (ip/ipaddress.c print_ifa_flags).  "temporary" is
# IFA_F_SECONDARY on an IPv6 address.
IFA_F = {
    "secondary": 0x01, "temporary": 0x01, "nodad": 0x02, "optimistic": 0x04,
    "dadfailed": 0x08, "home": 0x10, "deprecated": 0x20, "tentative": 0x40,
}
IFA_F_PERMANENT = 0x80

# include/uapi/linux/rtnetlink.h, under iproute2's names (rt_scopes)
SCOPE = {"global": 0, "universe": 0, "site": 200, "link": 253, "host": 254,
         "nowhere": 255}

RTM_NEWADDR = 20
IFA_LOCAL = 2


def die(msg):
    sys.exit("kat_to_rocq.py: " + msg)


def link_flags(names):
    """ifi_flags from ip's flag list: iproute2's print_link_flags prints
    NO-CARRIER for UP without RUNNING and never prints RUNNING itself."""
    flags = 0
    for n in names:
        if n in IFF:
            flags |= IFF[n]
        elif n in ("NO-CARRIER", "M-DOWN"):
            pass
        else:
            try:
                flags |= int(n, 16)
            except ValueError:
                die("unknown link flag %r" % n)
    if flags & IFF["UP"] and "NO-CARRIER" not in names:
        flags |= IFF_RUNNING
    return flags


def mac(s):
    return [int(x, 16) for x in s.split(":")] if s else []


def ip4(s):
    return [int(x) for x in s.split(".")]


def ip6(s):
    import ipaddress
    return list(ipaddress.IPv6Address(s).packed)


def addr_flags(a):
    f = 0 if a.get("dynamic") else IFA_F_PERMANENT
    for k, bit in IFA_F.items():
        if a.get(k):
            f |= bit
    return f


def scope(s):
    if isinstance(s, int):
        return s
    if s in SCOPE:
        return SCOPE[s]
    try:
        return int(s)
    except ValueError:
        die("unknown scope %r" % s)


def zlist(xs):
    return "[" + "; ".join(("(%d)" % x) if x < 0 else str(x) for x in xs) + "]"


def bytes_term(bs):
    return "map (Z_to_bv 8) " + zlist(list(bs))


def ifaddr_term(a, fam):
    if fam == "inet":
        local = ip4(a["local"])
        peer = ip4(a["address"]) if "address" in a else local
        brd = ip4(a["broadcast"]) if "broadcast" in a else [0, 0, 0, 0]
        label = list(a.get("label", "").encode())
    else:
        local = ip6(a["local"])
        peer = ip6(a["address"]) if "address" in a else [0] * 16
        brd, label = [], []
    return "mkIfAddr %d %d %d (%s) (%s) (%s) (%s)" % (
        a["prefixlen"], addr_flags(a), scope(a["scope"]),
        bytes_term(local), bytes_term(peer), bytes_term(brd), bytes_term(label))


def iface_term(link, addr):
    lt = link.get("link_type")
    if lt not in ARPHRD:
        die("unknown link_type %r" % lt)
    a4 = [ifaddr_term(a, "inet") for a in addr.get("addr_info", [])
          if a["family"] == "inet"]
    a6 = [ifaddr_term(a, "inet6") for a in addr.get("addr_info", [])
          if a["family"] == "inet6"]
    alts = ["(%s)" % bytes_term(n.encode()) for n in link.get("altnames", [])]
    return ("mkIface (%s)\n      [%s] %d %d %d\n      (%s)\n      (%s)\n"
            "      [%s]\n      [%s]") % (
        bytes_term(link["ifname"].encode()), "; ".join(alts), link["ifindex"],
        ARPHRD[lt], link_flags(link.get("flags", [])),
        bytes_term(mac(link.get("address", ""))),
        bytes_term(mac(link.get("broadcast", ""))),
        ";\n       ".join(a4), ";\n       ".join(a6))


def perturb_first_local(dgrams):
    """The datagrams with the last byte of the first IFA_LOCAL of an
    RTM_NEWADDR message changed: one address of the dump, changed."""
    out = [bytearray(bytes.fromhex(d)) for d in dgrams]
    for d in out:
        off = 0
        while len(d) - off >= 16:
            length, mtype = struct.unpack_from("<IH", d, off)
            if mtype == RTM_NEWADDR:
                a = off + 16 + 8
                while a + 4 <= off + length:
                    alen, atype = struct.unpack_from("<HH", d, a)
                    if atype == IFA_LOCAL and alen >= 5:
                        d[a + alen - 1] ^= 0x01
                        return [bytes(x).hex() for x in out]
                    a += (alen + 3) & ~3
            if length < 16:
                break
            off += (length + 3) & ~3
    die("no IFA_LOCAL to change")


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("capture")
    ap.add_argument("--out", required=True)
    ap.add_argument("--control", action="store_true")
    args = ap.parse_args(argv)

    raw = open(args.capture, "rb").read()
    cap = json.loads(raw)
    if cap.get("gvisor_evidence"):
        die("the capture was taken under gVisor")
    addrs = {a["ifindex"]: a for a in cap["ip_addr"]}
    ifaces = [iface_term(l, addrs.get(l["ifindex"], {})) for l in cap["ip_link"]]

    dumps = []
    for name in ("getifaddrs", "if_nameindex"):
        link, addr = cap[name]["dumps"]
        for tag, d in (("link", link), ("addr", addr)):
            if "send_errno" in d or "recv_errno" in d:
                die("%s %s: the kernel refused the dump" % (name, tag))
            dumps.append(("%s_%s" % (name, tag), d))

    out = []
    w = out.append
    w("(* Generated by tools/netlink_conformance/kat_to_rocq.py%s from\n"
      "   %s (sha256 %s).\n"
      "   Kernel: %s %s %s.  Known answer: %s. *)\n"
      % (" --control" if args.control else "", args.capture,
         hashlib.sha256(raw).hexdigest(), cap["uname"]["system"],
         cap["uname"]["release"], cap["uname"]["machine"], cap["ip_version"]))
    w("From Stdlib Require Import ZArith List.\n"
      "From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.\n"
      "From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Net.Rtnetlink Net.Netlink.\n"
      "From LinuxProcessSemantics.Tests Require Import NetlinkKat.\n"
      "Import ListNotations.\nLocal Open Scope Z_scope.\n\n")
    w("(** The interfaces `ip -j link` and `ip -j addr` reported. *)\n"
      "Definition rec_ifaces : list Iface := [\n  %s].\n\n"
      % ";\n  ".join(ifaces))
    for tag, d in dumps:
        dgrams = d["datagrams"]
        if args.control and tag == "getifaddrs_addr":
            dgrams = perturb_first_local(dgrams)
        w("Definition rec_%s_req : list byte :=\n  %s.\n" % (
            tag, bytes_term(bytes.fromhex(d["request"]))))
        w("Definition rec_%s_dgrams : list (list byte) := [\n  %s].\n\n" % (
            tag, ";\n  ".join("(%s)" % bytes_term(bytes.fromhex(g))
                               for g in dgrams)))

    if args.control:
        w("(** ONE ADDRESS OF THE DUMP CHANGED: the dump no longer parses as\n"
          "    the model's answer for the interfaces the kernel reported. *)\n"
          "Lemma kat_control_changed_address :\n"
          "  nl_kat_dump rec_ifaces rec_getifaddrs_addr_req rec_getifaddrs_addr_dgrams\n"
          "  = false.\nProof. vm_compute. reflexivity. Qed.\n")
    else:
        for tag, _ in dumps:
            w("Lemma kat_%s :\n  nl_kat_dump rec_ifaces rec_%s_req rec_%s_dgrams = true.\n"
              "Proof. vm_compute. reflexivity. Qed.\n\n" % (tag, tag, tag))
        probes = cap["siocgifindex"]
        names = ["(%s)" % bytes_term(p["name"].encode()) for p in probes]
        want = [p["index"] if "index" in p else -p["errno"] for p in probes]
        w("(** SIOCGIFINDEX of each probed name: the index, or -ENODEV. *)\n"
          "Definition rec_probe_names : list (list byte) := [%s].\n"
          "Lemma kat_siocgifindex :\n"
          "  map (kat_ifindex rec_ifaces) rec_probe_names = %s.\n"
          "Proof. vm_compute. reflexivity. Qed.\n"
          % ("; ".join(names), zlist(want)))
    with open(args.out, "w") as f:
        f.write("".join(out))


if __name__ == "__main__":
    main()
