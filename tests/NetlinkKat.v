(** * NetlinkKat — reading a NETLINK_ROUTE dump taken on a real kernel as
      the model's answer

    tools/netlink_conformance/kat_to_rocq.py writes one Rocq file per
    capture (tests/netlink/*.json): the interface list that `ip -j link`
    and `ip -j addr` report, the requests musl sends, and every datagram
    the kernel answered with.  That file proves, by computation, that
    each dump PARSES AS THE MODEL'S ANSWER FOR THAT LIST:

    - the request parses as one the model answers ([Netlink.nl_request]);
    - each datagram splits into whole messages, at most the 8192 bytes
      musl's receive asks for;
    - each message, with the attributes the model leaves out removed
      ([nl_reduce_msg]), and so with its [nlmsg_len] counted again, is
      one of the model's messages, the bytes the model leaves to the
      environment (the port id, the counters) read as the kernel wrote
      them;
    - each datagram is a batch [Netlink.nl_recv] may deliver: the next
      messages of the model's queue, one or more, that fit the buffer
      ([Netlink.nl_batches]);
    - and the datagrams use up the queue, NLMSG_DONE last.

    THE PARSE IS THIS FILE'S, NOT THE MODEL'S, so a defect in the model's
    encoder does not hide in it: it keeps the attributes of the types the
    model emits and drops the others, and leaves every other byte as the
    kernel wrote it. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi Net.Rtnetlink Net.Netlink
  Fs.Ioctl.
Import ListNotations.
Local Open Scope Z_scope.

Definition le_at (bs : list byte) (off n : nat) : Z :=
  bytes_le_to_Z (firstn n (skipn off bs)).

Definition align4 (n : nat) : nat := ((n + 3) / 4 * 4)%nat.

(** The attributes in [bs] (a run of [struct nlattr]s) whose type is in
    [keep], each with its padding; [None] when an attribute runs past
    the end.  [fuel] bounds the walk. *)
Fixpoint keep_attrs (fuel : nat) (keep : list Z) (bs : list byte) : option (list byte) :=
  match fuel with
  | O => None
  | S fuel' =>
      match bs with
      | [] => Some []
      | _ =>
          let len := Z.to_nat (le_at bs 0 2) in
          let ty := le_at bs 2 2 in
          let step := align4 len in
          if (len <? 4)%nat || (length bs <? len)%nat then None
          else
            let here := firstn (Nat.min step (length bs)) bs in
            match keep_attrs fuel' keep (skipn step bs) with
            | None => None
            | Some rest =>
                Some ((if existsb (Z.eqb ty) keep then here else []) ++ rest)
            end
      end
  end.

(** One message, its attributes outside the model's removed and its
    [nlmsg_len] counted again.  RTM_NEWLINK keeps IFLA_ADDRESS,
    IFLA_BROADCAST, IFLA_IFNAME and IFLA_STATS after its 16-byte
    [ifinfomsg]; RTM_NEWADDR keeps IFA_ADDRESS, IFA_LOCAL, IFA_LABEL and
    IFA_BROADCAST after its 8-byte [ifaddrmsg]; NLMSG_DONE and
    NLMSG_ERROR stay whole. *)
Definition nl_reduce_msg (msg : list byte) : option (list byte) :=
  let ty := le_at msg 4 2 in
  let rebuild (fixed : nat) (keep : list Z) :=
    match keep_attrs (length msg) keep (skipn (16 + fixed) msg) with
    | None => None
    | Some attrs =>
        let body := firstn fixed (skipn 16 msg) ++ attrs in
        Some (le32 (16 + Z.of_nat (length body)) ++ firstn 12 (skipn 4 msg) ++ body)
    end in
  if Z.eqb ty RTM_NEWLINK then
    rebuild 16%nat [IFLA_ADDRESS; IFLA_BROADCAST; IFLA_IFNAME; IFLA_STATS]
  else if Z.eqb ty RTM_NEWADDR then
    rebuild 8%nat [IFA_ADDRESS; IFA_LOCAL; IFA_LABEL; IFA_BROADCAST]
  else if Z.eqb ty NLMSG_DONE || Z.eqb ty NLMSG_ERROR then Some msg
  else None.

(** A datagram as its messages, each [nlmsg_len] long and the next at the
    next multiple of 4, as musl's [NLMSG_NEXT] walks it. *)
Fixpoint nl_split (fuel : nat) (bs : list byte) : option (list (list byte)) :=
  match fuel with
  | O => None
  | S fuel' =>
      match bs with
      | [] => Some []
      | _ =>
          let len := Z.to_nat (le_at bs 0 4) in
          if (len <? 16)%nat || (length bs <? len)%nat then None
          else
            match nl_split fuel' (skipn (align4 len) bs) with
            | None => None
            | Some rest => Some (firstn len bs :: rest)
            end
      end
  end.

Fixpoint all_some {A} (l : list (option A)) : option (list A) :=
  match l with
  | [] => Some []
  | Some x :: r => match all_some r with Some r' => Some (x :: r') | None => None end
  | None :: _ => None
  end.

(** The datagram as the model's receive would have to deliver it: its
    messages, reduced, back to back. *)
Definition nl_reduce_dgram (d : list byte) : option (list byte) :=
  match nl_split (S (length d)) d with
  | None | Some [] => None
  | Some msgs => option_map (@concat byte) (all_some (map nl_reduce_msg msgs))
  end.

(** The receive buffer musl's [__netlink_enumerate] passes. *)
Definition MUSL_RECV : Z := 8192.

(** The datagram is the batch of some [k] of the queue's next messages,
    and what is left of the queue after it. *)
Fixpoint batch_match (cs : list (nlpat * list nlpat)) (bs : list byte) : option (list nlpat) :=
  match cs with
  | [] => None
  | (p, rest) :: r => if pat_match p bs then Some rest else batch_match r bs
  end.

Fixpoint nl_kat (q : list nlpat) (dgrams : list (list byte)) : bool :=
  match dgrams with
  | [] => match q with [] => true | _ => false end
  | d :: ds =>
      (Z.of_nat (length d) <=? MUSL_RECV)
      && match nl_reduce_dgram d with
         | None => false
         | Some bs =>
             match batch_match (nl_batches [] q MUSL_RECV) bs with
             | None => false
             | Some q' => nl_kat q' ds
             end
         end
  end.

(** One dump: the request the model answers, and its datagrams read as
    the model's queue for [ifs]. *)
Definition nl_kat_dump (ifs : list Iface) (req : list byte) (dgrams : list (list byte)) : bool :=
  match nl_request req with
  | None => false
  | Some (r, seq) => nl_kat (nl_dump r seq ifs) dgrams
  end.

(** SIOCGIFINDEX of [name] as the model answers it for [ifs]: the index,
    or -ENODEV. *)
Definition kat_ifindex (ifs : list Iface) (name : list byte) : Z :=
  let ifr := firstn 40 (name ++ repeat (Z_to_bv 8 0) 40) in
  match ifaces_find_name ifs (ifreq_name ifr) with
  | Some dev => if_index dev
  | None => - ENODEV
  end.
