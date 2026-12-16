# netlink_conformance — the NETLINK_ROUTE known answer

The model answers musl 1.2.5's `getifaddrs` and `if_nameindex` (the
`RTM_GETLINK` and `RTM_GETADDR` dumps of a `NETLINK_ROUTE` socket,
`Sys/Net/Netlink.v` and `Sys/Net/Rtnetlink.v`) and `SIOCGIFINDEX`
(`Sys/Fs/Ioctl.v`) from the launch's interface set (`State.in_ifaces`).
These tools check those answers against a real kernel.

## Taking a capture

    tools/netlink_conformance/run-capture.sh OUT.json
    tools/netlink_conformance/run-capture.sh OUT.json --netns-fixture

`capture.py` takes the dumps exactly as musl does (one socket, a 20-byte
request sent with `send`, `recv` of 8192 bytes with `MSG_DONTWAIT` until a
datagram holds `NLMSG_DONE`), keeps every datagram as the kernel wrote it,
asks `SIOCGIFINDEX` for every interface name, alternative name, a name cut
at its sixteenth byte, an alias spelling and an absent name, and records
`ip -j link` and `ip -j addr` of the same interfaces as the known answer.
It refuses to run under gVisor, whose netlink is not Linux's.
`run-capture.sh` fetches iproute2 without installing it when `ip` is not on
`PATH`. With `--netns-fixture` the capture runs in a new user and network
namespace that `fixture.sh` fills with interfaces the host does not have.

The capture must run on a real Linux kernel: in this project, a Job on the
`build-nosandbox` compute class of the build cluster.

## Replaying it

    python3 tools/netlink_conformance/kat_to_rocq.py CAPTURE.json --out FILE.v
    python3 tools/netlink_conformance/kat_to_rocq.py CAPTURE.json --out FILE.v --control

The first writes a Rocq file that states the interfaces `ip` reported as LPS
terms and proves, with `tests/NetlinkKat.v`, that every datagram of every
dump reads as the model's answer for them and that every `SIOCGIFINDEX`
answer is the model's. The second changes one address of the
`getifaddrs` address dump and proves that the dump no longer reads as the
model's answer. `tests/dune` has one pair of rules per capture under
`tests/netlink/`, so `dune build` runs both on every committed capture.
