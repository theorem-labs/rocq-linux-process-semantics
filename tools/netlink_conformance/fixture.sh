#!/bin/sh
# fixture.sh — give a fresh network namespace (unshare -rn) the interfaces
# the second known answer is taken on.  Each one makes the kernel take a
# path the host's two interfaces do not:
#
#   127.0.0.1        a name of digits and dots, which dev_valid_name
#                    (net/core/dev.c) accepts; a broadcast address; a
#                    secondary address with its own label; an IPv6
#                    address; an alternative name
#   p2p0             point-to-point addresses, IPv4 and IPv6, whose peer
#                    is IFA_ADDRESS
#   abcdefghijklmno  a name of IFNAMSIZ-1 bytes, the longest there is
#   é0               a name with bytes above 127
#   down0            a device that is down, with no address
#
# Six interfaces' RTM_NEWLINK messages do not fit one buffer, so the link
# dump comes in more than one datagram.
set -eu

ip link set lo up

ip link add 127.0.0.1 type dummy
ip link property add dev 127.0.0.1 altname dummy-alt-name
ip link set 127.0.0.1 up
ip addr add 192.0.2.1/24 brd + dev 127.0.0.1
ip addr add 192.0.2.7/24 dev 127.0.0.1 label 127.0.0.1:x
ip -6 addr add 2001:db8::1/64 dev 127.0.0.1 nodad

ip link add p2p0 type dummy
ip link set p2p0 up
ip addr add 198.51.100.1 peer 198.51.100.2/32 dev p2p0
ip -6 addr add 2001:db8:1::1 peer 2001:db8:1::2/128 dev p2p0 nodad

ip link add abcdefghijklmno type dummy
ip link set abcdefghijklmno up
ip addr add 203.0.113.5/24 dev abcdefghijklmno

ip link add é0 type dummy
ip link set é0 up

ip link add down0 type dummy
