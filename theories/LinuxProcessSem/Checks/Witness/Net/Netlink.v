(** * LinuxProcessSem.Checks.Witness.Net.Netlink — the witnesses of a
      NETLINK_ROUTE socket's send and receive, and their proofs

    Mirrors [Sys/Net/Netlink.v].  [Checks/Witness/Net/Socket.v] calls
    them from the [sendto] and [recvfrom] witnesses. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
Import ListNotations.
Open Scope bv_scope.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Witness Require Export Prelude.

(** A reading of a pattern: every byte the environment chooses as 0. *)
Definition nl_fill (p : nlpat) : list byte :=
  map (fun o => match o with Some b => b | None => Z_to_bv 8 0 end) p.

Lemma pat_match_fill : forall p, pat_match p (nl_fill p) = true.
Proof.
  induction p as [|[b|] p IH]; cbn; [reflexivity| |exact IH].
  unfold bv_eqb. rewrite Z.eqb_refl. exact IH.
Qed.

(** The success of a dump request, the answer to every other shape as
    [Netlink.nl_send] gives it. *)
Definition nl_send_witness (fd : word) (st : NlSock) (buf count : word) (i : SyscallInput)
    (m : Model) : outcome SyscallEffect :=
  if negb (nl_idle_b st) then Unmodeled
  else if w_is0 count then ret_outcome (errno_ret ENODATA) m
  else if (NL_SEND_MAX <? bv_unsigned count)%Z then Unmodeled
  else
    match copy_bytes_map (in_mem i) buf (bv_unsigned count) with
    | None => Ok (mkEffect (errno_ret EFAULT) [] [])
                 (with_fds (fd_insert (m_fds m) fd (FdNetlink (nl_with_bound st))) m) []
    | Some bs =>
        match nl_request bs with
        | None => Unmodeled
        | Some (req, seq) =>
            Ok (with_copyins [(buf, Z.to_nat (bv_unsigned count))] (mkEffect count [] []))
               (with_fds (fd_insert (m_fds m) fd
                  (FdNetlink (mkNlSock true (nl_dump req seq (m_ifaces m)) true
                                (Some (nl_enobufs_ack seq bs)) (nl_maxrecv st)))) m) []
        end
    end.

Lemma nl_send_witness_ok : forall fd st buf count i m,
  nl_send fd st buf count i m i m (nl_send_witness fd st buf count i m).
Proof.
  intros. unfold nl_send, nl_send_witness.
  destruct (negb (nl_idle_b st)); [apply unmodeled_intro|].
  destruct (w_is0 count); [apply pure_ok|].
  destruct (NL_SEND_MAX <? bv_unsigned count)%Z; [apply unmodeled_intro|].
  destruct (copy_bytes_map (in_mem i) buf (bv_unsigned count)) as [bs|].
  - destruct (nl_request bs) as [[req seq]|]; [|apply unmodeled_intro].
    apply alt_r. apply record_copyins_ok_empty; [reflexivity|].
    eapply bind_step; [unfold nl_set; apply modify_ok|]. apply pure_ok.
  - apply alt_r. eapply bind_step; [unfold nl_set; apply modify_ok|]. apply pure_ok.
Qed.

(** The first candidate, its chosen bytes 0, as [Netlink.nl_recv] takes
    it; the answer to every other shape as [nl_recv] gives it. *)
Definition nl_recv_witness (fd : word) (st : NlSock) (nonblock : bool) (buf size : word)
    (i : SyscallInput) (m : Model) : outcome SyscallEffect :=
  match nl_queue st with
  | [] => if nonblock && nl_live st then ret_outcome (errno_ret EAGAIN) m else Unmodeled
  | _ :: _ =>
      if negb (nl_recv_room_b st (bv_unsigned size)) then Unmodeled
      else
        match read_bytes_map (in_wmem i) buf size with
        | None => Unmodeled
        | Some _ =>
            match nl_recv_cands st (bv_unsigned size) with
            | [] => Unmodeled
            | (p, s) :: _ =>
                Ok (mkEffect (Z_to_bv 64 (Z.of_nat (length (nl_fill p))))
                             [(buf, nl_fill p)] [])
                   (with_fds (fd_insert (m_fds m) fd (FdNetlink s)) m) []
            end
        end
  end.

Lemma nl_recv_witness_ok : forall fd st nonblock buf size i m,
  nl_recv fd st nonblock buf size i m i m (nl_recv_witness fd st nonblock buf size i m).
Proof.
  intros. unfold nl_recv, nl_recv_witness.
  destruct (nl_queue st) as [|q0 q].
  { destruct (nonblock && nl_live st); [apply pure_ok|apply unmodeled_intro]. }
  destruct (negb (nl_recv_room_b st (bv_unsigned size))); [apply unmodeled_intro|].
  destruct (read_bytes_map (in_wmem i) buf size); [|apply unmodeled_intro].
  destruct (nl_recv_cands st (bv_unsigned size)) as [|[p s] cs] eqn:Hc;
    [apply unmodeled_intro|].
  assert (Hm : nl_first_match ((p, s) :: cs) (nl_fill p) = Some s).
  { cbn [nl_first_match]. rewrite pat_match_fill. reflexivity. }
  assert (Ht :
    (pr <- choose (fun pr : list byte * NlSock =>
                     nl_first_match ((p, s) :: cs) (fst pr) = Some (snd pr)) ;;
     nl_set fd (snd pr) m ;;
     pure (mkEffect (Z_to_bv 64 (Z.of_nat (length (fst pr)))) [(buf, fst pr)] []))
      i m (Ok (mkEffect (Z_to_bv 64 (Z.of_nat (length (nl_fill p)))) [(buf, nl_fill p)] [])
               (with_fds (fd_insert (m_fds m) fd (FdNetlink s)) m) [])).
  { eapply bind_step; [apply (choose_ok _ (nl_fill p, s)); exact Hm|]. cbn [fst snd].
    eapply bind_step; [unfold nl_set; apply modify_ok|]. apply pure_ok. }
  destruct (nl_live st); [apply alt_r|]; exact Ht.
Qed.
