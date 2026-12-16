(** * LinuxProcessSem.Sys.Net.Netlink — a NETLINK_ROUTE socket's dump:
      the request a send carries, and the messages a receive takes

    This file answers to Linux [net/netlink/af_netlink.c] (Linux
    v6.18.46, commit 1f99e9ab748f): [netlink_sendmsg], [netlink_recvmsg],
    [netlink_dump], [__netlink_dump_start], [netlink_ack] and
    [netlink_autobind].  It holds no syscall entry point: [sendto] and
    [recvfrom] ([Net.Socket]) reach these on a [State.FdNetlink]
    descriptor.  The messages are [Net.Rtnetlink]'s.

    WHAT IS ANSWERED.  musl 1.2.5's [__netlink_enumerate]
    (src/network/netlink.c) is the shape: [send(fd, req, 20, 0)] of one
    dump request, then [recv(fd, buf, 8192, MSG_DONTWAIT)] until a
    datagram holds NLMSG_DONE or NLMSG_ERROR.  A send of any other
    request, or of a request while a dump's messages are still queued,
    declines.

    THE WHOLE DUMP IS QUEUED AT THE SEND.  Linux builds it a buffer at a
    time: the first in the send ([__netlink_dump_start] calls
    [netlink_dump]), each next one in the receive that took the one
    before ([netlink_recvmsg] calls [netlink_dump] while [cb_running]).
    How many messages fit one buffer depends on the sizes of the
    kernel's messages, which carry attributes the model leaves out, so a
    receive may take any number of whole messages, one or more, that
    fits its buffer.  A datagram never splits a message.

    TRUST BOUNDARY: this file is part of the trusted specification. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Syscall Uapi Net.Rtnetlink.
Import ListNotations.
Open Scope bv_scope.
Open Scope sys_scope.

(** Bytes [bs] are a reading of pattern [p]: as long, and equal at every
    byte the pattern fixes. *)
Fixpoint pat_match (p : nlpat) (bs : list byte) : bool :=
  match p, bs with
  | [], [] => true
  | None :: p', _ :: bs' => pat_match p' bs'
  | Some b :: p', b' :: bs' => bv_eqb b b' && pat_match p' bs'
  | _, _ => false
  end.

(** THE DUMP REQUESTS THE MODEL ANSWERS, and the [nlmsg_seq] each carries:
    exactly one message, 20 bytes ([nlmsg_len] 20: the header and a
    [struct rtgenmsg] with its 3 bytes of padding), [nlmsg_flags]
    NLM_F_REQUEST|NLM_F_DUMP, and

    - RTM_GETLINK of family AF_UNSPEC: [rtnetlink_rcv_msg]
      (net/core/rtnetlink.c) takes [rtnl_dump_ifinfo], and
      [rtnl_valid_dump_ifinfo_req] parses no attribute out of a payload
      shorter than [struct ifinfomsg];
    - RTM_GETADDR of family AF_UNSPEC ([rtnl_dump_all]), AF_INET
      ([inet_dump_ifaddr]) or AF_INET6 ([inet6_dump_ifaddr]).

    The [nlmsg_pid] and the padding are not read: a socket without
    NETLINK_GET_STRICT_CHK gets no check of either.  Every other request
    declines: other families of RTM_GETLINK reach another dumpit
    (AF_BRIDGE's [rtnl_bridge_getlink]); other flags or lengths change
    what the kernel parses. *)
Definition nl_request (bs : list byte) : option (NlReq * Z) :=
  match bs with
  | [l0; l1; l2; l3; t0; t1; f0; f1; s0; s1; s2; s3; _; _; _; _; fam; _; _; _] =>
      if negb (Z.eqb (bytes_le_to_Z [l0; l1; l2; l3]) 20) then None
      else if negb (Z.eqb (bytes_le_to_Z [f0; f1]) (Z.lor NLM_F_REQUEST NLM_F_DUMP))
      then None
      else
        let seq := bytes_le_to_Z [s0; s1; s2; s3] in
        let ty := bytes_le_to_Z [t0; t1] in
        let fm := bv_unsigned fam in
        if Z.eqb ty RTM_GETLINK then
          (if Z.eqb fm AF_UNSPEC then Some (NrLink, seq) else None)
        else if Z.eqb ty RTM_GETADDR then
          (if (Z.eqb fm AF_UNSPEC || Z.eqb fm AF_INET || Z.eqb fm AF_INET6)%bool
           then Some (NrAddr fm, seq) else None)
        else None
  | _ => None
  end.

(** The message [netlink_ack] queues when the dump's first buffer cannot
    be allocated: NLMSG_ERROR, flags 0 (the error is not 0 and the socket
    has not set NETLINK_CAP_ACK, so the request is appended and the
    message is not capped), the request's [nlmsg_seq], then [struct
    nlmsgerr] (the error, -ENOBUFS, and the request's header) and the
    request's payload: the 20 request bytes after the error. *)
Definition nl_enobufs_ack (seq : Z) (req : list byte) : nlpat :=
  nlmsg NLMSG_ERROR 0 seq (known (le32 (- ENOBUFS) ++ req)).

(** The failures of [netlink_autobind], which runs at a send while the
    socket has no port id: [netlink_insert] returns what
    [rhashtable_lookup_insert_key] (include/linux/rhashtable.h,
    lib/rhashtable.c) returns but -EEXIST, which makes autobind try the
    next id: -ENOMEM (no bucket, or no table to grow into), -E2BIG (the
    table holds [max_elems], 2^31, sockets) and -EBUSY, which
    [netlink_insert] turns into -EOVERFLOW. *)
Definition nl_autobind_errnos : list Z := [ENOMEM; EOVERFLOW; E2BIG].

(** A send above this length could be [netlink_sendmsg]'s -EMSGSIZE
    ([len > sk->sk_sndbuf - 32]), and [sk_sndbuf] is the sysctl
    net.core.wmem_default, which the model does not know.  The sysctl
    has a floor of [SOCK_MIN_SNDBUF] (include/net/sock.h), above 4096,
    so no send of 4064 bytes or fewer gets -EMSGSIZE.  Longer sends
    decline. *)
Definition NL_SEND_MAX : Z := 4064.

(** The socket has no dump: nothing queued, and no dump the kernel
    stopped. *)
Definition nl_idle_b (st : NlSock) : bool :=
  match nl_queue st with
  | [] => nl_live st
  | _ :: _ => false
  end.

Definition nl_set (fd : word) (st : NlSock) (m : Model) : Sys unit :=
  set_fds (fd_insert (m_fds m) fd (FdNetlink st)).

Definition nl_with_bound (st : NlSock) : NlSock :=
  mkNlSock true (nl_queue st) (nl_live st) (nl_ack st) (nl_maxrecv st).

(** The failures that precede the copy of the request: [netlink_autobind]'s
    at the first send (the socket stays unbound), then the -ENOBUFS of
    [netlink_alloc_large_skb] (the socket is bound by then). *)
Definition nl_send_early (fd : word) (st : NlSock) (m : Model) : Sys SyscallEffect :=
  if nl_bound st then (nl_set fd (nl_with_bound st) m ;; err_ret ENOBUFS)
  else alt (e <- errno_from nl_autobind_errnos ;; err_ret e)
           (nl_set fd (nl_with_bound st) m ;; err_ret ENOBUFS).

(** [netlink_sendmsg] on an idle NETLINK_ROUTE socket, with no address
    (the socket is not connected, so the request goes to the kernel,
    port 0, group 0) and no control message, in the kernel's order:

    1. A zero length is -ENODATA, before anything else.
    2. [netlink_autobind] and [netlink_alloc_large_skb]
       ([nl_send_early]).
    3. [memcpy_from_msg] of the request: -EFAULT when a byte of it cannot
       be read ([sendto]'s [import_ubuf] already judged the range).
    4. [netlink_unicast] hands it to [rtnetlink_rcv], whose
       [netlink_rcv_skb] runs [rtnetlink_rcv_msg] and starts the dump;
       the send returns its length.  The socket then holds the dump
       ([Rtnetlink.nl_dump]) and the error message the kernel would hold
       instead had the dump's first buffer failed ([NlSock]'s [nl_ack]).

    The copy is in the ledger of the outcomes past it.  [security_netlink_send]
    is the environment's: the model describes a kernel with no denying
    LSM. *)
Definition nl_send (fd : word) (st : NlSock) (buf count : word) (i : SyscallInput)
    (m : Model) : Sys SyscallEffect :=
  if negb (nl_idle_b st) then unmodeled
  else if w_is0 count then err_ret ENODATA
  else if (NL_SEND_MAX <? bv_unsigned count)%Z then unmodeled
  else
    match copy_bytes_map (in_mem i) buf (bv_unsigned count) with
    | None => alt (nl_send_early fd st m) (nl_set fd (nl_with_bound st) m ;; err_ret EFAULT)
    | Some bs =>
        match nl_request bs with
        | None => unmodeled
        | Some (req, seq) =>
            alt (nl_send_early fd st m)
                (record_copyins [(buf, Z.to_nat (bv_unsigned count))]
                   (nl_set fd (mkNlSock true (nl_dump req seq (m_ifaces m)) true
                                 (Some (nl_enobufs_ack seq bs)) (nl_maxrecv st)) m ;;
                    ret_only count))
        end
    end.

(** A RECEIVE BUFFER NO DATAGRAM CAN OVERFLOW.  [netlink_dump] sizes each
    buffer at [max(NLMSG_GOODSIZE, max_recvmsg_len)] at most and trims it
    to that size, and [NLMSG_GOODSIZE] is below a page, 4096 bytes on
    riscv64.  [max_recvmsg_len] is the largest length a receive has
    asked for ([nl_maxrecv]).  A buffer at least as long as both takes
    every datagram whole; a shorter one could get a cut datagram with
    the rest of it lost ([MSG_TRUNC]), and the model declines it. *)
Definition nl_recv_room_b (st : NlSock) (size : Z) : bool :=
  ((4096 <=? size) && (nl_maxrecv st <=? size))%Z.

(** The first [k] messages of [q], for each [k] from 1 whose messages fit
    [room] bytes, with the messages after them. *)
Fixpoint nl_batches (pre : nlpat) (q : list nlpat) (room : Z) : list (nlpat * list nlpat) :=
  match q with
  | [] => []
  | p :: r =>
      let pre' := pre ++ p in
      if (Z.of_nat (length pre') <=? room)%Z then (pre', r) :: nl_batches pre' r room
      else []
  end.

(** WHAT A RECEIVE OF [size] BYTES MAY TAKE, each with the state it
    leaves: on a dump's first read, the error message instead of the
    dump (the dump then stopped); and the first [k] queued messages for
    every [k] that fits.  The receive records its length in
    [nl_maxrecv]. *)
Definition nl_recv_cands (st : NlSock) (size : Z) : list (nlpat * NlSock) :=
  let mx := Z.max (nl_maxrecv st) size in
  match nl_ack st with
  | Some a => [(a, mkNlSock (nl_bound st) [] false None mx)]
  | None => []
  end
  ++ map (fun pr => (fst pr, mkNlSock (nl_bound st) (snd pr) (nl_live st) None mx))
         (nl_batches [] (nl_queue st) size).

(** The state the first candidate the bytes read as leaves.  On every
    state a socket reaches no two candidates read the same bytes (each
    longer prefix is longer, and the error message is the only
    NLMSG_ERROR); taking the first keeps the state a function of what
    the receive wrote on every other state as well. *)
Fixpoint nl_first_match (cs : list (nlpat * NlSock)) (bs : list byte) : option NlSock :=
  match cs with
  | [] => None
  | (p, s) :: r => if pat_match p bs then Some s else nl_first_match r bs
  end.

(** [netlink_recvmsg] with no flag but MSG_DONTWAIT and no source
    address, the whole destination writable.

    - Nothing queued: [skb_recv_datagram] finds nothing; -EAGAIN when the
      call may not wait and no dump is stopped, and a decline when it
      would wait (no message will come for it).  Once the kernel has
      stopped a dump ([nl_live] false), the dump is still registered and
      a later [netlink_dump] may queue more of it, which the model does
      not follow: the receive declines.
    - Otherwise, when the buffer can take every datagram
      ([nl_recv_room_b]), the receive takes a candidate
      ([nl_recv_cands]) and returns its length.  While the dump runs, it
      may instead answer -ENOBUFS and stop the dump: [netlink_recvmsg]
      reports the failure of the next buffer ([netlink_dump]'s
      [alloc_skb], or the receive queue at [sk_rcvbuf]) through
      [sk_err] on the receive after it, and [netlink_ack] does the same
      when it cannot allocate the error message; the dump stays
      registered and delivers nothing the model follows. *)
Definition nl_recv (fd : word) (st : NlSock) (nonblock : bool) (buf size : word)
    (i : SyscallInput) (m : Model) : Sys SyscallEffect :=
  match nl_queue st with
  | [] => if nonblock && nl_live st then err_ret EAGAIN else unmodeled
  | _ :: _ =>
      if negb (nl_recv_room_b st (bv_unsigned size)) then unmodeled
      else
        match read_bytes_map (in_wmem i) buf size with
        | None => unmodeled
        | Some _ =>
            match nl_recv_cands st (bv_unsigned size) with
            | [] => unmodeled
            | cs =>
                let take :=
                  pr <- choose (fun pr : list byte * NlSock =>
                                  nl_first_match cs (fst pr) = Some (snd pr)) ;;
                  nl_set fd (snd pr) m ;;
                  pure (mkEffect (Z_to_bv 64 (Z.of_nat (length (fst pr))))
                                 [(buf, fst pr)] []) in
                if nl_live st
                then alt (nl_set fd (mkNlSock (nl_bound st) [] false None (nl_maxrecv st)) m ;;
                          err_ret ENOBUFS)
                         take
                else take
            end
        end
  end.
