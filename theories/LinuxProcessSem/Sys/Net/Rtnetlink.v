(** * LinuxProcessSem.Sys.Net.Rtnetlink — the messages of a NETLINK_ROUTE
      link dump or address dump

    This file answers to Linux [net/core/rtnetlink.c] (Linux v6.18.46,
    commit 1f99e9ab748f): [rtnl_dump_ifinfo] and [rtnl_fill_ifinfo] for a
    link dump, [rtnl_dump_all] for an address dump of every family, and
    the two fill functions [rtnl_dump_all] reaches through the address
    families it walks: [inet_fill_ifaddr] (net/ipv4/devinet.c) and
    [inet6_fill_ifaddr] (net/ipv6/addrconf.c).  It holds no syscall:
    [Net.Netlink] queues these messages on a send and delivers them on a
    receive.

    WHAT A MESSAGE HOLDS.  Each message is the kernel's [struct
    nlmsghdr] and fixed header in the kernel's layout, then the
    attributes musl 1.2.5 reads (src/network/getifaddrs.c
    [netlink_msg_to_ifaddr], src/network/if_nameindex.c
    [netlink_msg_to_nameindex]), each in the kernel's [struct nlattr]
    layout and in the order the kernel puts them.  The kernel puts more
    attributes than these (IFLA_TXQLEN, IFLA_MTU, IFA_CACHEINFO, ...); the
    model leaves them out, and [nlmsg_len] counts the attributes it
    holds.  SCOPE.md states this: a program that reads an attribute the
    model leaves out is outside what the model describes.

    A message is a byte PATTERN: [None] is a byte the environment chooses
    when the message is read.  Two fields are such bytes: [nlmsg_pid],
    the port id [netlink_autobind] gave the socket, and the payload of
    IFLA_STATS, the device's counters at the time of the dump.

    TRUST BOUNDARY: this file is part of the trusted specification. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
Import ListNotations.
Local Open Scope Z_scope.

(** A message as the model queues it; see the header. *)
Definition nlpat : Type := list (option byte).

(** include/uapi/linux/netlink.h, rtnetlink.h, if_link.h, if_addr.h. *)
Definition NLMSG_ERROR : Z := 2.
Definition NLMSG_DONE : Z := 3.
Definition NLM_F_REQUEST : Z := 0x1.
Definition NLM_F_MULTI : Z := 0x2.
Definition NLM_F_DUMP : Z := 0x300.
Definition RTM_NEWLINK : Z := 16.
Definition RTM_GETLINK : Z := 18.
Definition RTM_NEWADDR : Z := 20.
Definition RTM_GETADDR : Z := 22.
Definition IFLA_ADDRESS : Z := 1.
Definition IFLA_BROADCAST : Z := 2.
Definition IFLA_IFNAME : Z := 3.
Definition IFLA_STATS : Z := 7.
Definition IFA_ADDRESS : Z := 1.
Definition IFA_LOCAL : Z := 2.
Definition IFA_LABEL : Z := 3.
Definition IFA_BROADCAST : Z := 4.

(** [sizeof(struct rtnl_link_stats)]: 24 [__u32] counters
    (include/uapi/linux/if_link.h), the payload of IFLA_STATS. *)
Definition RTNL_LINK_STATS_SIZE : nat := 96.

Definition known (bs : list byte) : nlpat := map Some bs.
Definition le16 (z : Z) : list byte := Z_to_le_bytes 2 z.
Definition le32 (z : Z) : list byte := Z_to_le_bytes 4 z.

(** [nla_padlen]: the zero bytes [__nla_reserve] (lib/nlattr.c) writes
    after a payload of [n] bytes, up to the next multiple of 4. *)
Definition nla_pad (n : nat) : list byte :=
  repeat (Z_to_bv 8 0) ((4 - n mod 4) mod 4).

(** One attribute as [nla_put] lays it down: [nla_len] (4 plus the
    payload's length, the padding not counted), [nla_type], the payload,
    the padding. *)
Definition nla (ty : Z) (payload : nlpat) : nlpat :=
  known (le16 (4 + Z.of_nat (length payload)) ++ le16 ty)
  ++ payload ++ known (nla_pad (length payload)).

(** One message as [nlmsg_put] and [nlmsg_end] lay it down: [nlmsg_len]
    (the header's 16 bytes and everything after it), [nlmsg_type],
    [nlmsg_flags], [nlmsg_seq] (the request's), [nlmsg_pid] (the
    socket's port id, the environment's), then the payload.  Every
    payload here is a multiple of 4 bytes long, so no padding follows. *)
Definition nlmsg (ty flags seq : Z) (payload : nlpat) : nlpat :=
  known (le32 (16 + Z.of_nat (length payload)) ++ le16 ty ++ le16 flags ++ le32 seq)
  ++ repeat None 4 ++ payload.

(** A byte string the kernel holds as zero skips its attribute: the
    tests [ifa->ifa_address &&], [ifa->ifa_local &&],
    [ifa->ifa_broadcast &&] of [inet_fill_ifaddr] and
    [!ipv6_addr_any(&ifa->peer_addr)] of [inet6_fill_ifaddr]. *)
Definition nonzero_b (bs : list byte) : bool :=
  existsb (fun b => negb (Z.eqb (bv_unsigned b) 0)) bs.

(** A C string the kernel holds is present when its first byte is not
    NUL: [ifa->ifa_label[0] &&]. *)
Definition cstr_present_b (bs : list byte) : bool :=
  match bs with
  | b :: _ => negb (Z.eqb (bv_unsigned b) 0)
  | [] => false
  end.

(* ---------------------------------------------------------------- links *)

(** [struct ifinfomsg] as [rtnl_fill_ifinfo] fills it: [ifi_family]
    AF_UNSPEC, [__ifi_pad] 0, [ifi_type] [dev->type], [ifi_index]
    [dev->ifindex], [ifi_flags] [netif_get_flags(dev)], [ifi_change] 0
    (a dump passes [change = 0]). *)
Definition ifinfomsg (i : Iface) : list byte :=
  [Z_to_bv 8 AF_UNSPEC; Z_to_bv 8 0] ++ le16 (if_type i) ++ le32 (if_index i)
  ++ le32 (if_flags i) ++ le32 0.

(** The attributes musl reads, in [rtnl_fill_ifinfo]'s order: IFLA_IFNAME
    ([nla_put_string]: the name and its NUL), then, when [dev->addr_len]
    is not 0, IFLA_ADDRESS and IFLA_BROADCAST ([nla_put] of [addr_len]
    bytes each), then IFLA_STATS, which [rtnl_fill_stats] reserves after
    IFLA_STATS64 and fills with [copy_rtnl_link_stats]. *)
Definition link_attrs (i : Iface) : nlpat :=
  nla IFLA_IFNAME (known (if_name i ++ [Z_to_bv 8 0]))
  ++ (match if_hwaddr i with
      | [] => []
      | hw => nla IFLA_ADDRESS (known hw) ++ nla IFLA_BROADCAST (known (if_brdaddr i))
      end)
  ++ nla IFLA_STATS (repeat None RTNL_LINK_STATS_SIZE).

(** One RTM_NEWLINK message of a link dump: [rtnl_dump_ifinfo] calls
    [rtnl_fill_ifinfo] with type RTM_NEWLINK and [flags = NLM_F_MULTI]. *)
Definition link_msg (seq : Z) (i : Iface) : nlpat :=
  nlmsg RTM_NEWLINK NLM_F_MULTI seq (known (ifinfomsg i) ++ link_attrs i).

(* ------------------------------------------------------------ addresses *)

(** [struct ifaddrmsg]: [ifa_family], [ifa_prefixlen], [ifa_flags] (a
    [__u8]), [ifa_scope], [ifa_index] the device's index. *)
Definition ifaddrmsg (fam idx : Z) (a : IfAddr) : list byte :=
  [Z_to_bv 8 fam; Z_to_bv 8 (ifa_prefixlen a); Z_to_bv 8 (ifa_flags8 a);
   Z_to_bv 8 (ifa_scope a)] ++ le32 idx.

(** [inet_fill_ifaddr]'s attributes musl reads, in its order: IFA_ADDRESS
    ([ifa_address]), IFA_LOCAL ([ifa_local]), IFA_BROADCAST, IFA_LABEL
    ([nla_put_string]: the label and its NUL), each only when the
    kernel's value is not zero or empty. *)
Definition addr4_attrs (a : IfAddr) : nlpat :=
  (if nonzero_b (ifa_peer a) then nla IFA_ADDRESS (known (ifa_peer a)) else [])
  ++ (if nonzero_b (ifa_local a) then nla IFA_LOCAL (known (ifa_local a)) else [])
  ++ (if nonzero_b (ifa_brd a) then nla IFA_BROADCAST (known (ifa_brd a)) else [])
  ++ (if cstr_present_b (ifa_label a)
      then nla IFA_LABEL (known (ifa_label a ++ [Z_to_bv 8 0])) else []).

(** [inet6_fill_ifaddr]'s: IFA_LOCAL then IFA_ADDRESS (the peer) for a
    point-to-point address, IFA_ADDRESS alone otherwise. *)
Definition addr6_attrs (a : IfAddr) : nlpat :=
  if nonzero_b (ifa_peer a)
  then nla IFA_LOCAL (known (ifa_local a)) ++ nla IFA_ADDRESS (known (ifa_peer a))
  else nla IFA_ADDRESS (known (ifa_local a)).

(** One RTM_NEWADDR message: [inet_dump_addr] and [inet6_dump_addr] fill
    with event RTM_NEWADDR and [flags = NLM_F_MULTI]. *)
Definition addr4_msg (seq idx : Z) (a : IfAddr) : nlpat :=
  nlmsg RTM_NEWADDR NLM_F_MULTI seq (known (ifaddrmsg AF_INET idx a) ++ addr4_attrs a).
Definition addr6_msg (seq idx : Z) (a : IfAddr) : nlpat :=
  nlmsg RTM_NEWADDR NLM_F_MULTI seq (known (ifaddrmsg AF_INET6 idx a) ++ addr6_attrs a).

(** The message that ends a dump: [netlink_dump_done]
    (net/netlink/af_netlink.c) puts NLMSG_DONE with [NLM_F_MULTI] and
    the 4-byte [dump_done_errno], 0 for a dump that ran to its end. *)
Definition done_msg (seq : Z) : nlpat :=
  nlmsg NLMSG_DONE NLM_F_MULTI seq (known (le32 0)).

(* ------------------------------------------------------------ the order *)

(** THE KERNEL'S ORDER OF DEVICES: every dump here walks
    [for_each_netdev_dump] (include/linux/netdevice.h), which iterates
    [net->dev_by_index], an xarray keyed by [ifindex], in increasing
    index.  So the devices come in increasing [if_index], whatever order
    the input lists them in.  An insertion sort, stable on equal indices
    (which no namespace holds). *)
Fixpoint iface_insert (i : Iface) (l : list Iface) : list Iface :=
  match l with
  | [] => [i]
  | j :: r => if if_index i <=? if_index j then i :: l else j :: iface_insert i r
  end.

Definition ifaces_by_index (ifs : list Iface) : list Iface :=
  fold_right iface_insert [] ifs.

(** A dump request the model answers ([Net.Netlink.nl_request]):
    RTM_GETLINK of family AF_UNSPEC, or RTM_GETADDR of family AF_UNSPEC,
    AF_INET or AF_INET6. *)
Inductive NlReq :=
  | NrLink
  | NrAddr (fam : Z).

(** THE MESSAGES OF ONE DUMP, IN THE KERNEL'S ORDER, ENDING IN
    NLMSG_DONE.

    - RTM_GETLINK: one RTM_NEWLINK per device, in index order
      ([rtnl_dump_ifinfo]).
    - RTM_GETADDR, AF_INET or AF_INET6: [rtnetlink_rcv_msg] finds that
      family's dumpit ([inet_dump_ifaddr], [inet6_dump_ifaddr]), which
      walks the devices in index order and, on each, its unicast
      addresses in list order ([in_dev_dump_ifaddr], [in6_dump_addrs]
      with UNICAST_ADDR).
    - RTM_GETADDR, AF_UNSPEC: [rtnl_dump_all] calls the dumpit of each
      family from 1 up, so every IPv4 address (family 2) before every
      IPv6 address (family 10).  The families after them that register
      an RTM_GETADDR dumpit report addresses an [Iface] does not hold.

    The last message is [done_msg]. *)
Definition nl_dump (req : NlReq) (seq : Z) (ifs : list Iface) : list nlpat :=
  let L := ifaces_by_index ifs in
  match req with
  | NrLink => map (link_msg seq) L
  | NrAddr fam =>
      (if Z.eqb fam AF_INET6 then []
       else flat_map (fun i => map (addr4_msg seq (if_index i)) (if_addrs4 i)) L)
      ++ (if Z.eqb fam AF_INET then []
          else flat_map (fun i => map (addr6_msg seq (if_index i)) (if_addrs6 i)) L)
  end ++ [done_msg seq].
