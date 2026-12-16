(** * LinuxProcessSem.Checks.Sys.Net.Netlink — the checkers of a
      NETLINK_ROUTE socket's send and receive, and their proofs

    Mirrors [Sys/Net/Netlink.v]: [check_nl_send] is [Netlink.nl_send]'s
    acceptor and [check_nl_recv] [Netlink.nl_recv]'s.
    [Checks/Sys/Net/Socket.v] calls them from the [sendto] and [recvfrom]
    checkers. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
Import ListNotations.
Open Scope bv_scope.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Export Prelude.

(** The model a write of [st] at [fd] leaves. *)
Definition nl_model (fd : word) (st : NlSock) (m : Model) : Model :=
  with_fds (fd_insert (m_fds m) fd (FdNetlink st)) m.

Lemma nl_set_ok : forall fd st m i, nl_set fd st m i m (Ok tt (nl_model fd st m) []).
Proof. reflexivity. Qed.

(** Two errno returns of distinct small errnos differ. *)
Local Lemma errno_ret_neq : forall a b, a <> b -> (1 <= a <= 4095)%Z -> (1 <= b <= 4095)%Z ->
  bv_eqb (errno_ret a) (errno_ret b) = false.
Proof.
  intros a b Hne Ha Hb. unfold bv_eqb. apply Z.eqb_neq.
  rewrite !errno_ret_unsigned by lia. lia.
Qed.

(* ------------------------------------------------------------- send *)

Lemma nl_send_early_ok_iff : forall fd st m i eff m' evs,
  nl_send_early fd st m i m (Ok eff m' evs) <->
  ((eff = mkEffect (errno_ret ENOBUFS) [] [] /\ m' = nl_model fd (nl_with_bound st) m
    /\ evs = [])
   \/ (nl_bound st = false
       /\ (exists e, In e nl_autobind_errnos /\ eff = mkEffect (errno_ret e) [] [])
       /\ m' = m /\ evs = [])).
Proof.
  intros fd st m i eff m' evs. unfold nl_send_early, nl_set.
  destruct (nl_bound st) eqn:Hb; sys_unfold; split; intro H.
  - inv_ok. left. auto.
  - destruct H as [(-> & -> & ->) | (Hf & _)]; [|discriminate Hf].
    exists tt, (nl_model fd (nl_with_bound st) m), [], []. auto.
  - destruct H as [H|H]; inv_ok.
    + right. split; [reflexivity|]. split; [eauto|auto].
    + left. auto.
  - destruct H as [(-> & -> & ->) | (_ & (e & He & ->) & -> & ->)].
    + right. exists tt, (nl_model fd (nl_with_bound st) m), [], []. auto.
    + left. exists e, m, [], []. split; [exists e; auto|auto].
Qed.

Lemma nl_send_early_no_unmodeled : forall fd st m i, ~ nl_send_early fd st m i m Unmodeled.
Proof.
  intros fd st m i H. unfold nl_send_early, nl_set in H.
  destruct (nl_bound st); sys_unfold; inv_ok.
Qed.

(** The failures before the copy, by their effect: -ENOBUFS, which binds
    the socket, or (unbound) one of [netlink_autobind]'s, which does
    not.  Every other effect is no such failure. *)
Definition check_nl_early (fd : word) (st : NlSock) (eff : SyscallEffect) (m : Model)
    : check_result :=
  match eff with
  | mkEffectU ret [] [] [] [] [] =>
      if bv_eqb ret (errno_ret ENOBUFS) then CheckOk (nl_model fd (nl_with_bound st) m) []
      else if (negb (nl_bound st) && errno_ret_in nl_autobind_errnos ret)%bool
      then CheckOk m []
      else CheckReject
  | _ => CheckReject
  end.

Local Lemma autobind_errnos_range : forall e, In e nl_autobind_errnos -> (1 <= e <= 4095)%Z.
Proof.
  intros e He. cbn in He. unfold ENOMEM, EOVERFLOW, E2BIG in He.
  destruct He as [<-|[<-|[<-|[]]]]; lia.
Qed.

Local Lemma autobind_errnos_not_enobufs : forall e, In e nl_autobind_errnos -> e <> ENOBUFS.
Proof.
  intros e He. cbn in He. unfold ENOMEM, EOVERFLOW, E2BIG, ENOBUFS in *.
  destruct He as [<-|[<-|[<-|[]]]]; discriminate.
Qed.

Lemma check_nl_early_ok_iff : forall fd st eff m m' evs i,
  check_nl_early fd st eff m = CheckOk m' evs <-> nl_send_early fd st m i m (Ok eff m' evs).
Proof.
  intros fd st eff m m' evs i. rewrite nl_send_early_ok_iff. unfold check_nl_early.
  destruct eff as [ret ws zs us cs cis].
  destruct ws as [|w ws]; [|split; [discriminate|];
    intros [(H & _) | (_ & (e & _ & H) & _)]; discriminate H].
  destruct zs as [|z zs]; [|split; [discriminate|];
    intros [(H & _) | (_ & (e & _ & H) & _)]; discriminate H].
  destruct us as [|u us]; [|split; [discriminate|];
    intros [(H & _) | (_ & (e & _ & H) & _)]; discriminate H].
  destruct cs as [|c cs]; [|split; [discriminate|];
    intros [(H & _) | (_ & (e & _ & H) & _)]; discriminate H].
  destruct cis as [|ci cis]; [|split; [discriminate|];
    intros [(H & _) | (_ & (e & _ & H) & _)]; discriminate H].
  destruct (bv_eqb ret (errno_ret ENOBUFS)) eqn:Eb.
  - apply bv_eqb_eq in Eb. subst ret. split.
    + intro H. inversion H; subst. left. auto.
    + intros [(_ & -> & ->) | (_ & (e & He & H1) & _ & _)]; [reflexivity|].
      exfalso. apply (f_equal eff_ret) in H1. cbn in H1.
      pose proof (errno_ret_neq ENOBUFS e
                    (fun Heq => autobind_errnos_not_enobufs e He (eq_sym Heq))
                    ltac:(unfold ENOBUFS; lia) (autobind_errnos_range e He)) as Hn.
      rewrite H1, bv_eqb_refl in Hn. discriminate.
  - destruct ((negb (nl_bound st) && errno_ret_in nl_autobind_errnos ret)%bool) eqn:Ea.
    + apply andb_true_iff in Ea as [Hb Hin]. apply negb_true_iff in Hb.
      apply errno_ret_in_true in Hin as (e & He & ->). split.
      * intro H. inversion H; subst. right. split; [exact Hb|]. split; [eauto|auto].
      * intros [(H1 & _ & _) | (_ & _ & -> & ->)]; [|reflexivity].
        exfalso. apply (f_equal eff_ret) in H1. cbn in H1. rewrite H1, bv_eqb_refl in Eb.
        discriminate.
    + split; [discriminate|].
      intros [(H1 & _ & _) | (Hb & (e & He & H1) & _ & _)].
      * apply (f_equal eff_ret) in H1. cbn in H1. subst ret. rewrite bv_eqb_refl in Eb.
        discriminate.
      * apply (f_equal eff_ret) in H1. cbn in H1. subst ret.
        rewrite Hb, (errno_ret_in_intro _ _ He) in Ea. discriminate.
Qed.

Lemma check_nl_early_no_unmodeled : forall fd st eff m,
  check_nl_early fd st eff m <> CheckUnmodeled.
Proof.
  intros fd st [ret ws zs us cs cis] m. unfold check_nl_early.
  destruct ws; [destruct zs; [destruct us; [destruct cs; [destruct cis|]|]|]|];
    try discriminate.
  destruct (bv_eqb ret (errno_ret ENOBUFS)); [discriminate|].
  destruct ((negb (nl_bound st) && errno_ret_in nl_autobind_errnos ret)%bool); discriminate.
Qed.

(** [Netlink.nl_send]'s acceptor, test for test. *)
Definition check_nl_send (fd : word) (st : NlSock) (buf count : word) (i : SyscallInput)
    (eff : SyscallEffect) (m : Model) : check_result :=
  if negb (nl_idle_b st) then CheckUnmodeled
  else if w_is0 count then check_ret_only eff (errno_ret ENODATA) m []
  else if (NL_SEND_MAX <? bv_unsigned count)%Z then CheckUnmodeled
  else
    match copy_bytes_map (in_mem i) buf (bv_unsigned count) with
    | None =>
        match check_nl_early fd st eff m with
        | CheckOk m' evs => CheckOk m' evs
        | _ => check_ret_only eff (errno_ret EFAULT) (nl_model fd (nl_with_bound st) m) []
        end
    | Some bs =>
        match nl_request bs with
        | None => CheckUnmodeled
        | Some (req, seq) =>
            match check_nl_early fd st eff m with
            | CheckOk m' evs => CheckOk m' evs
            | _ =>
                check_ret_only_copyins [(buf, Z.to_nat (bv_unsigned count))] eff count
                  (nl_model fd (mkNlSock true (nl_dump req seq (m_ifaces m)) true
                                 (Some (nl_enobufs_ack seq bs)) (nl_maxrecv st)) m) []
            end
        end
    end.

Lemma check_nl_send_sound_ok : forall fd st buf count i eff m m' evs,
  check_nl_send fd st buf count i eff m = CheckOk m' evs ->
  nl_send fd st buf count i m i m (Ok eff m' evs).
Proof.
  intros fd st buf count i eff m m' evs H.
  unfold check_nl_send in H. unfold nl_send.
  destruct (negb (nl_idle_b st)); [discriminate|].
  destruct (w_is0 count).
  { apply check_ret_only_ok_iff in H as (-> & -> & ->). apply pure_ok. }
  destruct (NL_SEND_MAX <? bv_unsigned count)%Z; [discriminate|].
  destruct (copy_bytes_map (in_mem i) buf (bv_unsigned count)) as [bs|].
  - destruct (nl_request bs) as [[req seq]|]; [|discriminate].
    destruct (check_nl_early fd st eff m) as [m1 evs1| |] eqn:He.
    + inversion H; subst. apply alt_l.
      exact (proj1 (check_nl_early_ok_iff fd st eff m m' evs i) He).
    + apply alt_r. apply check_ret_only_copyins_ok_iff in H as (-> & -> & ->).
      apply record_copyins_ok_empty; [reflexivity|].
      eapply bind_ok0; [apply nl_set_ok|]. apply pure_ok.
    + apply alt_r. apply check_ret_only_copyins_ok_iff in H as (-> & -> & ->).
      apply record_copyins_ok_empty; [reflexivity|].
      eapply bind_ok0; [apply nl_set_ok|]. apply pure_ok.
  - destruct (check_nl_early fd st eff m) as [m1 evs1| |] eqn:He.
    + inversion H; subst. apply alt_l.
      exact (proj1 (check_nl_early_ok_iff fd st eff m m' evs i) He).
    + apply alt_r. apply check_ret_only_ok_iff in H as (-> & -> & ->).
      eapply bind_ok0; [apply nl_set_ok|]. apply pure_ok.
    + apply alt_r. apply check_ret_only_ok_iff in H as (-> & -> & ->).
      eapply bind_ok0; [apply nl_set_ok|]. apply pure_ok.
Qed.

Lemma check_nl_send_sound_unmodeled : forall fd st buf count i eff m,
  check_nl_send fd st buf count i eff m = CheckUnmodeled ->
  nl_send fd st buf count i m i m Unmodeled.
Proof.
  intros fd st buf count i eff m H.
  unfold check_nl_send in H. unfold nl_send.
  destruct (negb (nl_idle_b st)); [apply unmodeled_intro|].
  destruct (w_is0 count); [now apply check_ret_only_no_unmodeled in H|].
  destruct (NL_SEND_MAX <? bv_unsigned count)%Z; [apply unmodeled_intro|].
  destruct (copy_bytes_map (in_mem i) buf (bv_unsigned count)) as [bs|].
  - destruct (nl_request bs) as [[req seq]|]; [|apply unmodeled_intro].
    destruct (check_nl_early fd st eff m) eqn:He; [discriminate| |];
      now apply check_ret_only_copyins_no_unmodeled in H.
  - destruct (check_nl_early fd st eff m) eqn:He; [discriminate| |];
      now apply check_ret_only_no_unmodeled in H.
Qed.

Local Lemma check_nl_early_copyins : forall fd st r ws zs us cs ci cis m,
  check_nl_early fd st (mkEffectU r ws zs us cs (ci :: cis)) m = CheckReject.
Proof.
  intros. unfold check_nl_early. destruct ws; [destruct zs; [destruct us; [destruct cs|]|]|];
    reflexivity.
Qed.

Local Lemma check_nl_early_efault : forall fd st m,
  check_nl_early fd st (mkEffect (errno_ret EFAULT) [] []) m = CheckReject.
Proof.
  intros. unfold check_nl_early.
  rewrite (errno_ret_neq EFAULT ENOBUFS) by (unfold EFAULT, ENOBUFS; lia).
  replace (errno_ret_in nl_autobind_errnos (errno_ret EFAULT)) with false
    by (vm_compute; reflexivity).
  rewrite andb_false_r. reflexivity.
Qed.

Lemma check_nl_send_complete_ok : forall fd st buf count i eff m m' evs,
  nl_send fd st buf count i m i m (Ok eff m' evs) ->
  check_nl_send fd st buf count i eff m = CheckOk m' evs.
Proof.
  intros fd st buf count i eff m m' evs H.
  unfold nl_send in H. unfold check_nl_send.
  destruct (negb (nl_idle_b st)); [unfold unmodeled in H; discriminate|].
  destruct (w_is0 count).
  { unfold err_ret, ret_only, pure in H. inversion H; subst.
    apply check_ret_only_ok_iff. auto. }
  destruct (NL_SEND_MAX <? bv_unsigned count)%Z; [unfold unmodeled in H; discriminate|].
  destruct (copy_bytes_map (in_mem i) buf (bv_unsigned count)) as [bs|].
  - destruct (nl_request bs) as [[req seq]|]; [|unfold unmodeled in H; discriminate].
    destruct H as [H|H].
    + rewrite (proj2 (check_nl_early_ok_iff fd st eff m m' evs i) H). reflexivity.
    + apply record_copyins_ok_inv in H as (core & Hcore & ->).
      unfold nl_set in Hcore. sys_unfold. inv_ok.
      cbn [eff_copyins app]. rewrite check_nl_early_copyins.
      apply check_ret_only_copyins_refl.
  - destruct H as [H|H].
    + rewrite (proj2 (check_nl_early_ok_iff fd st eff m m' evs i) H). reflexivity.
    + unfold nl_set in H. sys_unfold. inv_ok.
      rewrite check_nl_early_efault. apply check_ret_only_ok_iff. auto.
Qed.

Lemma check_nl_send_complete_unmodeled : forall fd st buf count i eff m,
  nl_send fd st buf count i m i m Unmodeled ->
  check_nl_send fd st buf count i eff m = CheckUnmodeled.
Proof.
  intros fd st buf count i eff m H.
  unfold nl_send in H. unfold check_nl_send.
  destruct (negb (nl_idle_b st)); [reflexivity|].
  destruct (w_is0 count); [unfold err_ret, ret_only, pure in H; discriminate|].
  destruct (NL_SEND_MAX <? bv_unsigned count)%Z; [reflexivity|].
  destruct (copy_bytes_map (in_mem i) buf (bv_unsigned count)) as [bs|].
  - destruct (nl_request bs) as [[req seq]|]; [|reflexivity].
    exfalso. destruct H as [H|H]; [eapply nl_send_early_no_unmodeled; exact H|].
    apply record_copyins_unmodeled_inv in H. unfold nl_set in H. sys_unfold. inv_ok.
  - exfalso. destruct H as [H|H]; [eapply nl_send_early_no_unmodeled; exact H|].
    unfold nl_set in H. sys_unfold. inv_ok.
Qed.

(* ------------------------------------------------------------- receive *)

(** [Netlink.nl_recv]'s acceptor: the effect names the datagram, and the
    first candidate it reads as names the state; or -ENOBUFS, while the
    dump runs. *)
Definition check_nl_recv (fd : word) (st : NlSock) (nonblock : bool) (buf size : word)
    (i : SyscallInput) (eff : SyscallEffect) (m : Model) : check_result :=
  match nl_queue st with
  | [] =>
      if nonblock && nl_live st then check_ret_only eff (errno_ret EAGAIN) m []
      else CheckUnmodeled
  | _ :: _ =>
      if negb (nl_recv_room_b st (bv_unsigned size)) then CheckUnmodeled
      else
        match read_bytes_map (in_wmem i) buf size with
        | None => CheckUnmodeled
        | Some _ =>
            match nl_recv_cands st (bv_unsigned size) with
            | [] => CheckUnmodeled
            | cs =>
                match eff with
                | mkEffectU ret [(dst, bs)] [] [] [] [] =>
                    if (bv_eqb dst buf && bv_eqb ret (Z_to_bv 64 (Z.of_nat (length bs))))%bool
                    then match nl_first_match cs bs with
                         | Some st' => CheckOk (nl_model fd st' m) []
                         | None => CheckReject
                         end
                    else CheckReject
                | mkEffectU ret [] [] [] [] [] =>
                    if (nl_live st && bv_eqb ret (errno_ret ENOBUFS))%bool
                    then CheckOk (nl_model fd (mkNlSock (nl_bound st) [] false None
                                                 (nl_maxrecv st)) m) []
                    else CheckReject
                | _ => CheckReject
                end
            end
        end
  end.

(** What [take] admits, as a shape of the effect. *)
Local Lemma nl_take_ok_iff : forall cs fd buf m i eff m' evs,
  (pr <- choose (fun pr : list byte * NlSock => nl_first_match cs (fst pr) = Some (snd pr)) ;;
   nl_set fd (snd pr) m ;;
   pure (mkEffect (Z_to_bv 64 (Z.of_nat (length (fst pr)))) [(buf, fst pr)] [])) i m
    (Ok eff m' evs) <->
  exists bs st', nl_first_match cs bs = Some st'
    /\ eff = mkEffect (Z_to_bv 64 (Z.of_nat (length bs))) [(buf, bs)] []
    /\ m' = nl_model fd st' m /\ evs = [].
Proof.
  intros. unfold nl_set. sys_unfold. split; intro H.
  - destruct H as (pr & m1 & evs1 & evs2 & (pr' & Hm & Heq) & Hk & ->).
    inversion Heq; subst; clear Heq. destruct pr' as [bs st']. cbn [fst snd] in *.
    destruct Hk as (u & m2 & evs3 & evs4 & Hs & Hp & ->).
    inversion Hs; subst; clear Hs. inversion Hp; subst; clear Hp.
    exists bs, st'. split; [exact Hm|]. split; [reflexivity|]. split; reflexivity.
  - destruct H as (bs & st' & Hm & -> & -> & ->).
    exists (bs, st'), m, [], []. split; [exists (bs, st'); auto|].
    split; [|reflexivity].
    exists tt, (nl_model fd st' m), [], []. auto.
Qed.

Local Lemma nl_take_no_unmodeled : forall cs fd buf m i,
  ~ (pr <- choose (fun pr : list byte * NlSock => nl_first_match cs (fst pr) = Some (snd pr)) ;;
     nl_set fd (snd pr) m ;;
     pure (mkEffect (Z_to_bv 64 (Z.of_nat (length (fst pr)))) [(buf, fst pr)] [])) i m Unmodeled.
Proof. intros cs fd buf m i H. unfold nl_set in H. sys_unfold. inv_ok. Qed.

Local Lemma nl_enobufs_ok_iff : forall fd st m i eff m' evs,
  (nl_set fd (mkNlSock (nl_bound st) [] false None (nl_maxrecv st)) m ;; err_ret ENOBUFS)
    i m (Ok eff m' evs) <->
  (eff = mkEffect (errno_ret ENOBUFS) [] []
   /\ m' = nl_model fd (mkNlSock (nl_bound st) [] false None (nl_maxrecv st)) m
   /\ evs = []).
Proof.
  intros. unfold nl_set. sys_unfold. split; intro H.
  - inv_ok. auto.
  - destruct H as (-> & -> & ->). eexists tt, _, [], []. auto.
Qed.

Lemma check_nl_recv_sound_ok : forall fd st nonblock buf size i eff m m' evs,
  check_nl_recv fd st nonblock buf size i eff m = CheckOk m' evs ->
  nl_recv fd st nonblock buf size i m i m (Ok eff m' evs).
Proof.
  intros fd st nonblock buf size i eff m m' evs H.
  unfold check_nl_recv in H. unfold nl_recv.
  destruct (nl_queue st) as [|q0 q] eqn:Hq.
  { destruct (nonblock && nl_live st); [|discriminate].
    apply check_ret_only_ok_iff in H as (-> & -> & ->). apply pure_ok. }
  destruct (negb (nl_recv_room_b st (bv_unsigned size))); [discriminate|].
  destruct (read_bytes_map (in_wmem i) buf size) as [w|]; [|discriminate].
  destruct (nl_recv_cands st (bv_unsigned size)) as [|c cs] eqn:Hc; [discriminate|].
  destruct eff as [ret ws zs us cps cis].
  assert (Htake : forall bs st', nl_first_match (c :: cs) bs = Some st' ->
            (pr <- choose (fun pr : list byte * NlSock =>
                             nl_first_match (c :: cs) (fst pr) = Some (snd pr)) ;;
             nl_set fd (snd pr) m ;;
             pure (mkEffect (Z_to_bv 64 (Z.of_nat (length (fst pr)))) [(buf, fst pr)] []))
              i m (Ok (mkEffect (Z_to_bv 64 (Z.of_nat (length bs))) [(buf, bs)] [])
                       (nl_model fd st' m) [])).
  { intros bs st' Hm. apply nl_take_ok_iff. eauto 8. }
  destruct ws as [|[dst bs] [|w2 ws]];
    destruct zs; try discriminate; destruct us; try discriminate;
    destruct cps; try discriminate; destruct cis; try discriminate.
  - (* no write: -ENOBUFS while the dump runs *)
    destruct ((nl_live st && bv_eqb ret (errno_ret ENOBUFS))%bool) eqn:El; [|discriminate].
    apply andb_true_iff in El as [Hl Hr]. apply bv_eqb_eq in Hr. subst ret.
    inversion H; subst. rewrite Hl. apply alt_l. apply nl_enobufs_ok_iff. auto.
  - (* one write: a candidate *)
    destruct ((bv_eqb dst buf && bv_eqb ret (Z_to_bv 64 (Z.of_nat (length bs))))%bool) eqn:Ed;
      [|discriminate].
    apply andb_true_iff in Ed as [Hd Hr]. apply bv_eqb_eq in Hd. apply bv_eqb_eq in Hr.
    subst dst ret.
    destruct (nl_first_match (c :: cs) bs) as [st'|] eqn:Hm; [|discriminate].
    inversion H; subst.
    destruct (nl_live st); [apply alt_r|]; apply Htake; exact Hm.
Qed.

Lemma check_nl_recv_sound_unmodeled : forall fd st nonblock buf size i eff m,
  check_nl_recv fd st nonblock buf size i eff m = CheckUnmodeled ->
  nl_recv fd st nonblock buf size i m i m Unmodeled.
Proof.
  intros fd st nonblock buf size i eff m H.
  unfold check_nl_recv in H. unfold nl_recv.
  destruct (nl_queue st) as [|q0 q] eqn:Hq.
  { destruct (nonblock && nl_live st);
      [now apply check_ret_only_no_unmodeled in H|apply unmodeled_intro]. }
  destruct (negb (nl_recv_room_b st (bv_unsigned size))); [apply unmodeled_intro|].
  destruct (read_bytes_map (in_wmem i) buf size) as [w|]; [|apply unmodeled_intro].
  destruct (nl_recv_cands st (bv_unsigned size)) as [|c cs] eqn:Hc; [apply unmodeled_intro|].
  exfalso. destruct eff as [ret ws zs us cps cis].
  destruct ws as [|[dst bs] [|w2 ws]];
    destruct zs; try discriminate; destruct us; try discriminate;
    destruct cps; try discriminate; destruct cis; try discriminate.
  - destruct ((nl_live st && bv_eqb ret (errno_ret ENOBUFS))%bool); discriminate.
  - destruct ((bv_eqb dst buf && bv_eqb ret (Z_to_bv 64 (Z.of_nat (length bs))))%bool);
      [|discriminate].
    destruct (nl_first_match (c :: cs) bs); discriminate.
Qed.

Lemma check_nl_recv_complete_ok : forall fd st nonblock buf size i eff m m' evs,
  nl_recv fd st nonblock buf size i m i m (Ok eff m' evs) ->
  check_nl_recv fd st nonblock buf size i eff m = CheckOk m' evs.
Proof.
  intros fd st nonblock buf size i eff m m' evs H.
  unfold nl_recv in H. unfold check_nl_recv.
  destruct (nl_queue st) as [|q0 q] eqn:Hq.
  { destruct (nonblock && nl_live st); [|unfold unmodeled in H; discriminate].
    unfold err_ret, ret_only, pure in H. inversion H; subst.
    apply check_ret_only_ok_iff. auto. }
  destruct (negb (nl_recv_room_b st (bv_unsigned size))); [unfold unmodeled in H; discriminate|].
  destruct (read_bytes_map (in_wmem i) buf size) as [w|]; [|unfold unmodeled in H; discriminate].
  destruct (nl_recv_cands st (bv_unsigned size)) as [|c cs] eqn:Hc;
    [unfold unmodeled in H; discriminate|].
  assert (Htake : forall eff m' evs,
            (pr <- choose (fun pr : list byte * NlSock =>
                             nl_first_match (c :: cs) (fst pr) = Some (snd pr)) ;;
             nl_set fd (snd pr) m ;;
             pure (mkEffect (Z_to_bv 64 (Z.of_nat (length (fst pr)))) [(buf, fst pr)] []))
              i m (Ok eff m' evs) ->
            match eff with
            | mkEffectU ret [(dst, bs)] [] [] [] [] =>
                if (bv_eqb dst buf && bv_eqb ret (Z_to_bv 64 (Z.of_nat (length bs))))%bool
                then match nl_first_match (c :: cs) bs with
                     | Some st' => CheckOk (nl_model fd st' m) []
                     | None => CheckReject
                     end
                else CheckReject
            | mkEffectU ret [] [] [] [] [] =>
                if (nl_live st && bv_eqb ret (errno_ret ENOBUFS))%bool
                then CheckOk (nl_model fd (mkNlSock (nl_bound st) [] false None
                                             (nl_maxrecv st)) m) []
                else CheckReject
            | _ => CheckReject
            end = CheckOk m' evs).
  { intros eff0 m0 evs0 Ht. apply nl_take_ok_iff in Ht as (bs & st' & Hm & -> & -> & ->).
    rewrite !bv_eqb_refl. cbn [andb]. rewrite Hm. reflexivity. }
  destruct (nl_live st) eqn:Hl.
  - destruct H as [H|H]; [|exact (Htake _ _ _ H)].
    apply nl_enobufs_ok_iff in H as (-> & -> & ->).
    rewrite bv_eqb_refl. reflexivity.
  - exact (Htake _ _ _ H).
Qed.

Lemma check_nl_recv_complete_unmodeled : forall fd st nonblock buf size i eff m,
  nl_recv fd st nonblock buf size i m i m Unmodeled ->
  check_nl_recv fd st nonblock buf size i eff m = CheckUnmodeled.
Proof.
  intros fd st nonblock buf size i eff m H.
  unfold nl_recv in H. unfold check_nl_recv.
  destruct (nl_queue st) as [|q0 q] eqn:Hq.
  { destruct (nonblock && nl_live st);
      [unfold err_ret, ret_only, pure in H; discriminate|reflexivity]. }
  destruct (negb (nl_recv_room_b st (bv_unsigned size))); [reflexivity|].
  destruct (read_bytes_map (in_wmem i) buf size) as [w|]; [|reflexivity].
  destruct (nl_recv_cands st (bv_unsigned size)) as [|c cs] eqn:Hc; [reflexivity|].
  exfalso. destruct (nl_live st).
  - destruct H as [H|H]; [|eapply nl_take_no_unmodeled; exact H].
    unfold nl_set in H. sys_unfold. inv_ok.
  - eapply nl_take_no_unmodeled; exact H.
Qed.

(* ------------------------------------------------------------- frames *)

(** What the two acceptors may leave: the model as it was, or the model
    with one netlink socket's state rewritten; never an event.  The frame
    proofs over every dispatcher arm ([Checks.VmMapsDisjoint],
    [Checks.KillFree], [Checks.ClockFrame]) take these instead of opening
    the acceptors. *)
Lemma check_nl_early_model : forall fd st eff m m' evs,
  check_nl_early fd st eff m = CheckOk m' evs ->
  evs = [] /\ (m' = m \/ exists st', m' = nl_model fd st' m).
Proof.
  intros fd st [ret ws zs us cs cis] m m' evs H. unfold check_nl_early in H.
  destruct ws; [|discriminate]; destruct zs; [|discriminate];
    destruct us; [|discriminate]; destruct cs; [|discriminate];
    destruct cis; [|discriminate].
  destruct (bv_eqb ret (errno_ret ENOBUFS)).
  { injection H as <- <-. split; [reflexivity|]. right. eauto. }
  destruct ((negb (nl_bound st) && errno_ret_in nl_autobind_errnos ret)%bool);
    [|discriminate].
  injection H as <- <-. split; [reflexivity|]. left. reflexivity.
Qed.

Lemma check_nl_send_model : forall fd st buf count i eff m m' evs,
  check_nl_send fd st buf count i eff m = CheckOk m' evs ->
  evs = [] /\ (m' = m \/ exists st', m' = nl_model fd st' m).
Proof.
  intros fd st buf count i eff m m' evs H. unfold check_nl_send in H.
  destruct (negb (nl_idle_b st)); [discriminate|].
  destruct (w_is0 count).
  { apply check_ret_only_ok_iff in H as (_ & -> & ->). split; [reflexivity|].
    left. reflexivity. }
  destruct (NL_SEND_MAX <? bv_unsigned count)%Z; [discriminate|].
  destruct (copy_bytes_map (in_mem i) buf (bv_unsigned count)) as [bs|].
  - destruct (nl_request bs) as [[req seq]|]; [|discriminate].
    destruct (check_nl_early fd st eff m) as [m1 evs1| |] eqn:He.
    + injection H as <- <-. exact (check_nl_early_model _ _ _ _ _ _ He).
    + apply check_ret_only_copyins_ok_iff in H as (_ & -> & ->).
      split; [reflexivity|]. right. eauto.
    + apply check_ret_only_copyins_ok_iff in H as (_ & -> & ->).
      split; [reflexivity|]. right. eauto.
  - destruct (check_nl_early fd st eff m) as [m1 evs1| |] eqn:He.
    + injection H as <- <-. exact (check_nl_early_model _ _ _ _ _ _ He).
    + apply check_ret_only_ok_iff in H as (_ & -> & ->).
      split; [reflexivity|]. right. eauto.
    + apply check_ret_only_ok_iff in H as (_ & -> & ->).
      split; [reflexivity|]. right. eauto.
Qed.

Lemma check_nl_recv_model : forall fd st nonblock buf size i eff m m' evs,
  check_nl_recv fd st nonblock buf size i eff m = CheckOk m' evs ->
  evs = [] /\ (m' = m \/ exists st', m' = nl_model fd st' m).
Proof.
  intros fd st nonblock buf size i eff m m' evs H. unfold check_nl_recv in H.
  destruct (nl_queue st) as [|q0 q].
  { destruct (nonblock && nl_live st); [|discriminate].
    apply check_ret_only_ok_iff in H as (_ & -> & ->). split; [reflexivity|].
    left. reflexivity. }
  destruct (negb (nl_recv_room_b st (bv_unsigned size))); [discriminate|].
  destruct (read_bytes_map (in_wmem i) buf size) as [w|]; [|discriminate].
  destruct (nl_recv_cands st (bv_unsigned size)) as [|c cs]; [discriminate|].
  destruct eff as [ret ws zs us cps cis].
  destruct ws as [|[dst bs] [|w2 ws]];
    destruct zs; try discriminate; destruct us; try discriminate;
    destruct cps; try discriminate; destruct cis; try discriminate.
  - destruct ((nl_live st && bv_eqb ret (errno_ret ENOBUFS))%bool); [|discriminate].
    injection H as <- <-. split; [reflexivity|]. right. eauto.
  - destruct ((bv_eqb dst buf && bv_eqb ret (Z_to_bv 64 (Z.of_nat (length bs))))%bool);
      [|discriminate].
    destruct (nl_first_match (c :: cs) bs); [|discriminate].
    injection H as <- <-. split; [reflexivity|]. right. eauto.
Qed.
