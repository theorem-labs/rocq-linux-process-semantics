(** * LinuxProcessSem.Checks.ClockLaws — the clock laws of the model, proved
    Not part of the trusted specification: theorems ABOUT it.

    What the model records of time, and the laws a statement may use:

    - [clock_last m cid] is the last recorded reading of the monotone
      clock [cid] -- CLOCK_MONOTONIC (1), CLOCK_MONOTONIC_RAW (4) and
      CLOCK_BOOTTIME (7) -- in nanoseconds, [clock_age m cid] how many
      successful readings of it the process took since that record last
      rose, and [rt_last m] the last CLOCK_REALTIME reading
      ([State.m_real]).
    - THE READ LAW ([clock_gettime_read_law], and its [syscall_spec]
      form): a successful [clock_gettime] of 1, 4 or 7 writes a
      normalized timespec whose total is at least [clock_last] and below
      2^63 ns, and records it as the new [clock_last].
      [clock_gettime_valid_buffer_outcomes] says what else such a call can
      answer when its destination is writable: nothing but that success,
      and a decline once [clock_last] has reached the 2^63 ns envelope.
    - THE STEP LAW ([clock_step_law], [sstep_time_post] and their
      siblings): no machine step lowers any [clock_last], and none
      raises it past [KTIME_MAX] from at most [KTIME_MAX], over every
      arm of the dispatcher ([Checks.ClockFrame.check_syscall_time_frame]);
      so every clock a run from the launch reaches is at most
      [KTIME_MAX] ([star_init_clock_bound]).
    - THE AGE AND SPIN LAWS ([clock_age_law], [clock_spin_law]): a step
      that does not raise a clock does not lower its count, a read that
      does not raise it counts it while the count is below 2^32, and a
      read at a count of 2^32 or more raises it unless it is at
      [KTIME_MAX]; every rise restarts the count at 0
      ([sstep_clock_age_reset]).  A read is [clock_read_step], by the
      system call or the vDSO entry.  Each law is also stated for any
      step relation ([age_law_of] and its siblings) and holds of the
      specification that sets its rule; each control is that
      specification with one rule changed, and the law is false of it.
    - THE WAIT LAW ([ppoll_timeout_moves_the_clocks],
      [pselect6_timeout_moves_the_clocks],
      [nanosleep_completed_moves_the_clocks]): a wait that ran out its
      timeout [k] leaves CLOCK_MONOTONIC and CLOCK_BOOTTIME at least
      [Z.min (last + k) KTIME_MAX] and CLOCK_MONOTONIC_RAW at least
      [Z.min (last + k / 2) KTIME_MAX]
      ([Kernel.Time.Hrtimer.clocks_after_timeout]).  [epoll_pwait]
      never returns 0 ([epoll_pwait_never_zero]), so it is no such wait.
    - THE WALL CLOCK ([realtime_read_records], [gettimeofday_records],
      [sstep_rt_last]): a successful CLOCK_REALTIME reading -- a
      [clock_gettime] of 0, or a [gettimeofday] -- is recorded as
      [rt_last] and is not constrained by it, and no other step changes
      [rt_last].
    - THE LAUNCH ([init_config_clocks], [init_config_ages]): every
      recorded clock and every count starts at 0, below 2^62 ns, and no
      wall-clock reading the model allows is below that 0
      ([realtime_read_nonneg], [gettimeofday_read_nonneg]).

    Nothing here is assumed: no axiom, no admitted step. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase Fs State Monad Specs MemImageType RiscvSemantics Vdso Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import
  ExecutableSpecs VmMapsDisjoint StreamReset.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Export ClockFrame.
Import ListNotations.
Open Scope bv_scope.

(* =========================================================================
   What the model records
   ========================================================================= *)

(** The last recorded reading of monotone clock [cid], in nanoseconds.
    Any id other than 4 and 7 reads CLOCK_MONOTONIC's field; the laws
    below are stated for 1, 4 and 7. *)
Definition clock_last (m : Model) (cid : Z) : Z :=
  if Z.eqb cid CLOCK_MONOTONIC_RAW then bv_unsigned (m_raw m)
  else if Z.eqb cid CLOCK_BOOTTIME then bv_unsigned (m_boot m)
  else bv_unsigned (m_clock m).

(** The successful readings of monotone clock [cid] since its
    [clock_last] last rose ([State.TimeState.timest_clock_age]), by the
    same ids as [clock_last]. *)
Definition clock_age (m : Model) (cid : Z) : Z :=
  if Z.eqb cid CLOCK_MONOTONIC_RAW then bv_unsigned (m_raw_age m)
  else if Z.eqb cid CLOCK_BOOTTIME then bv_unsigned (m_boot_age m)
  else bv_unsigned (m_clock_age m).

(** The last CLOCK_REALTIME reading, in nanoseconds. *)
Definition rt_last (m : Model) : Z := bv_unsigned (m_real m).

Lemma clock_last_time : forall m m' cid, m_time m' = m_time m ->
  clock_last m' cid = clock_last m cid.
Proof. intros m m' cid H. unfold clock_last, m_clock, m_raw, m_boot. rewrite H. reflexivity. Qed.

Lemma clock_age_time : forall m m' cid, m_time m' = m_time m ->
  clock_age m' cid = clock_age m cid.
Proof.
  intros m m' cid H. unfold clock_age, m_clock_age, m_raw_age, m_boot_age. rewrite H. reflexivity.
Qed.

(** What [time_post] says of each [clock_last] and [clock_age]. *)
Lemma time_post_clock : forall m m', time_post m m' -> forall cid,
  (clock_last m cid <= clock_last m' cid)%Z
  /\ ((clock_last m cid <= KTIME_MAX)%Z -> (clock_last m' cid <= KTIME_MAX)%Z)
  /\ ((clock_last m' cid <= clock_last m cid)%Z -> (clock_age m cid <= clock_age m' cid)%Z)
  /\ ((clock_last m cid < clock_last m' cid)%Z -> clock_age m' cid = 0%Z).
Proof.
  intros m m' (Hc & Hr & Hb) cid. unfold clock_last, clock_age.
  destruct (cid =? CLOCK_MONOTONIC_RAW)%Z; [exact Hr|].
  destruct (cid =? CLOCK_BOOTTIME)%Z; [exact Hb|exact Hc].
Qed.

Lemma time_post_clock_last : forall m m', time_post m m' ->
  forall cid, (clock_last m cid <= clock_last m' cid)%Z.
Proof. intros m m' H cid. exact (proj1 (time_post_clock _ _ H cid)). Qed.

(* =========================================================================
   THE STEP LAW
   ========================================================================= *)

(** The step from [c] reads the wall clock: a pending [clock_gettime] of
    clock 0 or [gettimeofday], or a call into a vDSO entry that answers
    as one. *)
Definition step_reads_realtime (segs : list Segment) (c : config) : Prop :=
  (exists x8, ms_svc_pending (cfg_ms c) = Some x8
              /\ realtime_input (sys_input segs (cfg_ms c) x8) = true)
  \/ (exists fn n, ms_svc_pending (cfg_ms c) = None
        /\ vdso_entry_fn segs (ms_pc (cfg_ms c)) = Some fn
        /\ vdso_fn_sysno fn = Some n
        /\ realtime_input (sys_input segs (cfg_ms c) (Z_to_bv 64 n)) = true).

Local Lemma time_post_same_time : forall m0 m1 m2,
  m_time m2 = m_time m1 -> time_post m0 m1 -> time_post m0 m2.
Proof.
  intros m0 m1 m2 H Hp.
  unfold time_post, m_clock, m_raw, m_boot, m_clock_age, m_raw_age, m_boot_age in *.
  rewrite H. exact Hp.
Qed.

Local Lemma m_time_with_vdso_bump : forall m, m_time (with_vdso_bump m) = m_time m.
Proof. reflexivity. Qed.

Local Lemma post_of_spec : forall i m eff m1 evs m2,
  syscall_spec i m (Ok eff m1 evs) -> m_time m2 = m_time m1 ->
  time_post m m2 /\ (m_real m2 = m_real m \/ realtime_input i = true).
Proof.
  intros i m eff m1 evs m2 Hs Ht.
  destruct (syscall_spec_time_frame _ _ _ _ _ Hs) as [Hp Hr].
  split; [exact (time_post_same_time _ _ _ Ht Hp)|].
  destruct (realtime_input i) eqn:E; [right; reflexivity|left].
  unfold m_real. rewrite Ht. exact (Hr eq_refl).
Qed.

(** NO MACHINE STEP LOWERS A RECORDED MONOTONE CLOCK, and none but a
    wall-clock read changes the wall reading. *)
Theorem sstep_time_post : forall segs c evs c',
  sstep segs c evs (SNext c') ->
  time_post (cfg_model c) (cfg_model c')
  /\ (m_real (cfg_model c') = m_real (cfg_model c) \/ step_reads_realtime segs c).
Proof.
  intros segs c evs c' Hs.
  inversion Hs; subst; cbn [cfg_model].
  - (* an instruction *)
    match goal with H : mi_account_step _ _ _ = MachineOk _ |- _ =>
      pose proof (mi_account_step_time _ _ _ _ _ H) as Ht end.
    split; [exact (time_post_same_time _ _ _ Ht (time_post_refl _))|].
    left. unfold m_real. rewrite Ht. reflexivity.
  - (* a vDSO call *)
    match goal with
    | Hsp : syscall_spec _ _ (Ok _ ?m1 _), Hm : materialize_model_accesses ?m1 _ = Some ?m2 |- _ =>
        pose proof (materialize_model_accesses_time _ _ _ Hm) as Ht;
        destruct (post_of_spec _ _ _ _ _ (with_vdso_bump m2) Hsp
                    (eq_trans (m_time_with_vdso_bump m2) Ht)) as [Hp Hr]
    end.
    split; [exact Hp|]. destruct Hr as [Hr|Hr]; [left; exact Hr|].
    right. unfold step_reads_realtime. cbn [cfg_ms]. right.
    do 2 eexists. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    exact Hr.
  - (* a system call *)
    match goal with
    | Hsp : syscall_spec _ _ (Ok _ ?m1 _), Hm : materialize_model_accesses ?m1 _ = Some ?m2 |- _ =>
        pose proof (materialize_model_accesses_time _ _ _ Hm) as Ht;
        destruct (post_of_spec _ _ _ _ _ m2 Hsp Ht) as [Hp Hr]
    end.
    split; [exact Hp|]. destruct Hr as [Hr|Hr]; [left; exact Hr|].
    right. unfold step_reads_realtime. cbn [cfg_ms]. left.
    eexists. split; [eassumption|exact Hr].
  - (* exit *)
    match goal with
    | Hsp : syscall_spec _ _ (Ok _ ?m1 _) |- _ =>
        destruct (post_of_spec _ _ _ _ _ m1 Hsp eq_refl) as [Hp Hr]
    end.
    split; [exact Hp|]. destruct Hr as [Hr|Hr]; [left; exact Hr|].
    right. unfold step_reads_realtime. cbn [cfg_ms]. left.
    eexists. split; [eassumption|exact Hr].
  - (* killed *)
    match goal with
    | Hsp : syscall_spec _ _ (Ok _ ?m1 _) |- _ =>
        destruct (post_of_spec _ _ _ _ _ m1 Hsp eq_refl) as [Hp Hr]
    end.
    split; [exact Hp|]. destruct Hr as [Hr|Hr]; [left; exact Hr|].
    right. unfold step_reads_realtime. cbn [cfg_ms]. left.
    eexists. split; [eassumption|exact Hr].
Qed.

Corollary sstep_clock_last : forall segs c evs c',
  sstep segs c evs (SNext c') ->
  forall cid, (clock_last (cfg_model c) cid <= clock_last (cfg_model c') cid)%Z.
Proof.
  intros segs c evs c' Hs. exact (time_post_clock_last _ _ (proj1 (sstep_time_post _ _ _ _ Hs))).
Qed.

Corollary sstep_rt_last : forall segs c evs c',
  sstep segs c evs (SNext c') ->
  rt_last (cfg_model c') = rt_last (cfg_model c) \/ step_reads_realtime segs c.
Proof.
  intros segs c evs c' Hs. unfold rt_last.
  destruct (proj2 (sstep_time_post _ _ _ _ Hs)) as [E | R]; [left; rewrite E; reflexivity | right; exact R].
Qed.

(** The configured step relation is a part of [sstep], so it has the same
    laws. *)
Corollary sstep_cfg_clock_last : forall segs cfg c evs c',
  sstep_cfg segs cfg c evs (SNext c') ->
  forall cid, (clock_last (cfg_model c) cid <= clock_last (cfg_model c') cid)%Z.
Proof. intros segs cfg c evs c' Hs. exact (sstep_clock_last _ _ _ _ (sstep_cfg_sub _ _ _ _ _ Hs)). Qed.

Corollary sstep_cfg_rt_last : forall segs cfg c evs c',
  sstep_cfg segs cfg c evs (SNext c') ->
  rt_last (cfg_model c') = rt_last (cfg_model c) \/ step_reads_realtime segs c.
Proof. intros segs cfg c evs c' Hs. exact (sstep_rt_last _ _ _ _ (sstep_cfg_sub _ _ _ _ _ Hs)). Qed.

Corollary star_clock_last : forall segs c tr c',
  star segs c tr c' ->
  forall cid, (clock_last (cfg_model c) cid <= clock_last (cfg_model c') cid)%Z.
Proof.
  intros segs c tr c' H. induction H as [c0 | c1 evs c2 tr' c3 Hs _ IH]; intros cid; [lia|].
  pose proof (sstep_clock_last _ _ _ _ Hs cid). specialize (IH cid). lia.
Qed.

Corollary star_cfg_clock_last : forall segs cfg c tr c',
  star_cfg segs cfg c tr c' ->
  forall cid, (clock_last (cfg_model c) cid <= clock_last (cfg_model c') cid)%Z.
Proof. intros segs cfg c tr c' H. exact (star_clock_last _ _ _ _ (star_cfg_sub _ _ _ _ _ H)). Qed.

(** THE STEP LAW as a statement takes it: no step lowers [clock_last],
    and none raises it past [KTIME_MAX] from at most [KTIME_MAX] -- a
    reading stays below 2^63 ns and a wait's raise stops at
    [KTIME_MAX]. *)
Corollary clock_step_law : forall segs c evs c' cid,
  sstep segs c evs (SNext c') ->
  (clock_last (cfg_model c) cid <= clock_last (cfg_model c') cid)%Z
  /\ ((clock_last (cfg_model c) cid <= KTIME_MAX)%Z ->
      (clock_last (cfg_model c') cid <= KTIME_MAX)%Z).
Proof.
  intros segs c evs c' cid Hs.
  destruct (time_post_clock _ _ (proj1 (sstep_time_post _ _ _ _ Hs)) cid) as (H1 & H2 & _).
  split; [exact H1 | exact H2].
Qed.

Corollary sstep_clock_bound : forall segs c evs c' cid,
  sstep segs c evs (SNext c') -> (clock_last (cfg_model c) cid <= KTIME_MAX)%Z ->
  (clock_last (cfg_model c') cid <= KTIME_MAX)%Z.
Proof. intros segs c evs c' cid Hs. exact (proj2 (clock_step_law _ _ _ _ cid Hs)). Qed.

(** A step that does not raise a clock's [clock_last] does not lower its
    [clock_age]: only a rise restarts the count. *)
Corollary sstep_clock_age_keep : forall segs c evs c' cid,
  sstep segs c evs (SNext c') ->
  (clock_last (cfg_model c') cid <= clock_last (cfg_model c) cid)%Z ->
  (clock_age (cfg_model c) cid <= clock_age (cfg_model c') cid)%Z.
Proof.
  intros segs c evs c' cid Hs.
  exact (proj1 (proj2 (proj2 (time_post_clock _ _ (proj1 (sstep_time_post _ _ _ _ Hs)) cid)))).
Qed.

(** EVERY RISE RESTARTS THE COUNT.  For each of CLOCK_MONOTONIC (1),
    CLOCK_MONOTONIC_RAW (4) and CLOCK_BOOTTIME (7), a step that raises
    the clock's [clock_last] leaves its [clock_age] at 0, whether a read
    raised it -- by system call 113 or by the vDSO's clock_gettime
    entry, which answers from the one specification and so shares the
    one count ([Run.sstep_vdso_call]) -- or a wait did: a [ppoll] or
    [pselect6] that ran out its timeout, a completed or interrupted
    [nanosleep] ([State.with_clock] and its twins restart the count at a
    rise, [State.with_clock_read] and its twins too). *)
Corollary sstep_clock_age_reset : forall segs c evs c' cid,
  sstep segs c evs (SNext c') ->
  (clock_last (cfg_model c) cid < clock_last (cfg_model c') cid)%Z ->
  clock_age (cfg_model c') cid = 0%Z.
Proof.
  intros segs c evs c' cid Hs.
  exact (proj2 (proj2 (proj2 (time_post_clock _ _ (proj1 (sstep_time_post _ _ _ _ Hs)) cid)))).
Qed.

Corollary sstep_cfg_clock_step_law : forall segs cfg c evs c' cid,
  sstep_cfg segs cfg c evs (SNext c') ->
  (clock_last (cfg_model c) cid <= clock_last (cfg_model c') cid)%Z
  /\ ((clock_last (cfg_model c) cid <= KTIME_MAX)%Z ->
      (clock_last (cfg_model c') cid <= KTIME_MAX)%Z).
Proof. intros segs cfg c evs c' cid Hs. exact (clock_step_law _ _ _ _ cid (sstep_cfg_sub _ _ _ _ _ Hs)). Qed.

Corollary sstep_cfg_clock_age_keep : forall segs cfg c evs c' cid,
  sstep_cfg segs cfg c evs (SNext c') ->
  (clock_last (cfg_model c') cid <= clock_last (cfg_model c) cid)%Z ->
  (clock_age (cfg_model c) cid <= clock_age (cfg_model c') cid)%Z.
Proof. intros segs cfg c evs c' cid Hs. exact (sstep_clock_age_keep _ _ _ _ cid (sstep_cfg_sub _ _ _ _ _ Hs)). Qed.

Corollary sstep_cfg_clock_age_reset : forall segs cfg c evs c' cid,
  sstep_cfg segs cfg c evs (SNext c') ->
  (clock_last (cfg_model c) cid < clock_last (cfg_model c') cid)%Z ->
  clock_age (cfg_model c') cid = 0%Z.
Proof. intros segs cfg c evs c' cid Hs. exact (sstep_clock_age_reset _ _ _ _ cid (sstep_cfg_sub _ _ _ _ _ Hs)). Qed.

Corollary star_clock_bound : forall segs c tr c',
  star segs c tr c' ->
  forall cid, (clock_last (cfg_model c) cid <= KTIME_MAX)%Z ->
  (clock_last (cfg_model c') cid <= KTIME_MAX)%Z.
Proof.
  intros segs c tr c' H. induction H as [c0 | c1 evs c2 tr' c3 Hs _ IH]; intros cid Hb;
    [exact Hb|].
  exact (IH cid (sstep_clock_bound _ _ _ _ cid Hs Hb)).
Qed.

Corollary star_cfg_clock_bound : forall segs cfg c tr c',
  star_cfg segs cfg c tr c' ->
  forall cid, (clock_last (cfg_model c) cid <= KTIME_MAX)%Z ->
  (clock_last (cfg_model c') cid <= KTIME_MAX)%Z.
Proof. intros segs cfg c tr c' H. exact (star_clock_bound _ _ _ _ (star_cfg_sub _ _ _ _ _ H)). Qed.

(* =========================================================================
   THE READ LAW
   ========================================================================= *)

(** The three monotone clocks. *)
Definition mono_clock_id (cid : Z) : Prop :=
  cid = CLOCK_MONOTONIC \/ cid = CLOCK_MONOTONIC_RAW \/ cid = CLOCK_BOOTTIME.

Lemma clock_last_monotonic : forall m, clock_last m CLOCK_MONOTONIC = bv_unsigned (m_clock m).
Proof. reflexivity. Qed.
Lemma clock_last_raw : forall m, clock_last m CLOCK_MONOTONIC_RAW = bv_unsigned (m_raw m).
Proof. reflexivity. Qed.
Lemma clock_last_boot : forall m, clock_last m CLOCK_BOOTTIME = bv_unsigned (m_boot m).
Proof. reflexivity. Qed.
Lemma clock_age_monotonic : forall m, clock_age m CLOCK_MONOTONIC = bv_unsigned (m_clock_age m).
Proof. reflexivity. Qed.
Lemma clock_age_raw : forall m, clock_age m CLOCK_MONOTONIC_RAW = bv_unsigned (m_raw_age m).
Proof. reflexivity. Qed.
Lemma clock_age_boot : forall m, clock_age m CLOCK_BOOTTIME = bv_unsigned (m_boot_age m).
Proof. reflexivity. Qed.

Local Lemma efault_not_zero : errno_ret EFAULT <> Z_to_bv 64 0.
Proof. intro E. apply (f_equal bv_unsigned) in E. vm_compute in E. discriminate E. Qed.

Local Lemma check_clock_gettime_mono : forall i clkid tp eff m,
  bv_unsigned clkid = CLOCK_MONOTONIC ->
  check_clock_gettime i clkid tp eff m
  = check_monotone_read m_clock m_clock_age with_clock_read i tp eff m.
Proof.
  intros i clkid tp eff m E. unfold check_clock_gettime, clockid_percall_b.
  rewrite E. reflexivity.
Qed.

Local Lemma check_clock_gettime_raw : forall i clkid tp eff m,
  bv_unsigned clkid = CLOCK_MONOTONIC_RAW ->
  check_clock_gettime i clkid tp eff m
  = check_monotone_read m_raw m_raw_age with_raw_read i tp eff m.
Proof.
  intros i clkid tp eff m E. unfold check_clock_gettime, clockid_percall_b.
  rewrite E. reflexivity.
Qed.

Local Lemma check_clock_gettime_boot : forall i clkid tp eff m,
  bv_unsigned clkid = CLOCK_BOOTTIME ->
  check_clock_gettime i clkid tp eff m
  = check_monotone_read m_boot m_boot_age with_boot_read i tp eff m.
Proof.
  intros i clkid tp eff m E. unfold check_clock_gettime, clockid_percall_b.
  rewrite E. reflexivity.
Qed.

(** At a destination it can write whole, an accepted monotone read
    returns 0, and a declined one met the envelope. *)
Local Lemma check_monotone_read_ok_ret0 : forall last age save i tp w eff m m' evs,
  copy_bytes_map (in_wmem i) tp 16 = Some w ->
  check_monotone_read last age save i tp eff m = CheckOk m' evs -> eff_ret eff = Z_to_bv 64 0.
Proof.
  intros last age save i tp w [r ws zs us cs ci] m m' evs Hw H.
  unfold check_monotone_read in H.
  destruct (negb (Z.ltb (bv_unsigned (last m)) CLOCK_NS_ENVELOPE)); [discriminate H|].
  rewrite Hw in H.
  destruct ws as [|[a bs] ws']; [discriminate|].
  destruct ws' as [|? ?]; [|discriminate].
  destruct zs as [|? ?]; [|discriminate].
  destruct us as [|? ?]; [|discriminate].
  destruct cs as [|? ?]; [|discriminate].
  destruct ci as [|? ?]; [|discriminate].
  destruct (bv_eqb r (Z_to_bv 64 0) && bv_eqb a tp && monotone_ok_b bs (last m) (age m)) eqn:Hok;
    [|discriminate].
  apply andb_true_iff in Hok as [Hok _]. apply andb_true_iff in Hok as [Hr _].
  apply bv_eqb_eq in Hr. exact Hr.
Qed.

Local Lemma check_monotone_read_unmodeled_env : forall last age save i tp w eff m,
  copy_bytes_map (in_wmem i) tp 16 = Some w ->
  check_monotone_read last age save i tp eff m = CheckUnmodeled ->
  (CLOCK_NS_ENVELOPE <= bv_unsigned (last m))%Z.
Proof.
  intros last age save i tp w [r ws zs us cs ci] m Hw H.
  unfold check_monotone_read in H.
  destruct (Z.ltb (bv_unsigned (last m)) CLOCK_NS_ENVELOPE) eqn:Henv;
    [|apply Z.ltb_ge in Henv; exact Henv].
  exfalso. cbn [negb] in H. rewrite Hw in H.
  destruct ws as [|[a bs] [|? ?]]; destruct zs as [|? ?]; destruct us as [|? ?];
    destruct cs as [|? ?]; destruct ci as [|? ?]; try discriminate H.
  destruct (bv_eqb r (Z_to_bv 64 0) && bv_eqb a tp && monotone_ok_b bs (last m) (age m));
    discriminate H.
Qed.

(** A SUCCESSFUL READ OF 1, 4 OR 7 writes one normalized timespec whose
    total is at least the clock's last reading and below 2^63 ns, and
    records it as the clock's last reading. *)
Theorem clock_gettime_read_law : forall clkid tp i m eff m' evs,
  bv_unsigned clkid = CLOCK_MONOTONIC \/ bv_unsigned clkid = CLOCK_MONOTONIC_RAW
    \/ bv_unsigned clkid = CLOCK_BOOTTIME ->
  clock_gettime_spec clkid tp i m (Ok eff m' evs) ->
  eff_ret eff = Z_to_bv 64 0 ->
  exists bs, eff = mkEffect (Z_to_bv 64 0) [(tp, bs)] []
    /\ (tv_frac_of bs < 1000000000)%Z
    /\ (clock_last m (bv_unsigned clkid) <= timespec_ns bs < 2 ^ 63)%Z
    /\ clock_last m' (bv_unsigned clkid) = timespec_ns bs
    /\ m_real m' = m_real m /\ evs = [].
Proof.
  intros clkid tp i m eff m' evs Hid H Hr.
  apply check_clock_gettime_complete_ok in H.
  destruct Hid as [E|[E|E]];
    [ rewrite (check_clock_gettime_mono _ _ _ _ _ E) in H
    | rewrite (check_clock_gettime_raw _ _ _ _ _ E) in H
    | rewrite (check_clock_gettime_boot _ _ _ _ _ E) in H ];
    rewrite E.
  all: apply check_monotone_read_ok_inv in H.
  all: destruct H as [(-> & _ & _) | (bs & Heff & Hok & -> & ->)];
         [exfalso; exact (efault_not_zero Hr)|].
  all: destruct (timespec_ok_b_spec _ _ (proj1 (monotone_ok_b_spec _ _ _ Hok)))
         as (_ & Hfrac & Hle & Hv).
  all: exists bs; split; [exact Heff|]; split; [exact Hfrac|].
  - rewrite !clock_last_monotonic. split; [exact Hle|].
    rewrite m_clock_with_clock_read. split; [exact Hv|]. split; reflexivity.
  - rewrite !clock_last_raw. split; [exact Hle|].
    rewrite m_raw_with_raw_read. split; [exact Hv|]. split; reflexivity.
  - rewrite !clock_last_boot. split; [exact Hle|].
    rewrite m_boot_with_boot_read. split; [exact Hv|]. split; reflexivity.
Qed.

(** ...through the dispatcher, which is the form a step consumes. *)
Corollary syscall_clock_read_law : forall i m eff m' evs,
  in_sysno i = Z_to_bv 64 113 ->
  bv_unsigned (clockid32 (in_arg i 0)) = CLOCK_MONOTONIC
    \/ bv_unsigned (clockid32 (in_arg i 0)) = CLOCK_MONOTONIC_RAW
    \/ bv_unsigned (clockid32 (in_arg i 0)) = CLOCK_BOOTTIME ->
  syscall_spec i m (Ok eff m' evs) ->
  eff_ret eff = Z_to_bv 64 0 ->
  exists bs, eff = mkEffect (Z_to_bv 64 0) [(in_arg i 1, bs)] []
    /\ (tv_frac_of bs < 1000000000)%Z
    /\ (clock_last m (bv_unsigned (clockid32 (in_arg i 0))) <= timespec_ns bs < 2 ^ 63)%Z
    /\ clock_last m' (bv_unsigned (clockid32 (in_arg i 0))) = timespec_ns bs
    /\ m_real m' = m_real m /\ evs = [].
Proof.
  intros i m eff m' evs Hno Hid H Hr.
  apply (syscall_spec_at_113 _ _ _ Hno) in H.
  exact (clock_gettime_read_law _ _ _ _ _ _ _ Hid H Hr).
Qed.

(** WHAT ELSE A READ OF 1, 4 OR 7 CAN ANSWER, at a destination it can
    write whole: only that success, and a decline exactly when the
    clock's last reading has reached the 2^63 ns envelope -- a state no
    step reaches from the launch, since readings stay below it and a
    wait saturates at [KTIME_MAX].  No errno: -EFAULT needs a range
    [access_ok] refuses, and the spec has no other. *)
Theorem clock_gettime_valid_buffer_outcomes : forall clkid tp i m o w,
  bv_unsigned clkid = CLOCK_MONOTONIC \/ bv_unsigned clkid = CLOCK_MONOTONIC_RAW
    \/ bv_unsigned clkid = CLOCK_BOOTTIME ->
  copy_bytes_map (in_wmem i) tp 16 = Some w ->
  clock_gettime_spec clkid tp i m o ->
  (o = Unmodeled /\ (CLOCK_NS_ENVELOPE <= clock_last m (bv_unsigned clkid))%Z)
  \/ (exists eff m' evs, o = Ok eff m' evs /\ eff_ret eff = Z_to_bv 64 0).
Proof.
  intros clkid tp i m o w Hid Hw H.
  destruct o as [eff m' evs|].
  - right. exists eff, m', evs. split; [reflexivity|].
    apply check_clock_gettime_complete_ok in H.
    destruct Hid as [E|[E|E]];
      [ rewrite (check_clock_gettime_mono _ _ _ _ _ E) in H
      | rewrite (check_clock_gettime_raw _ _ _ _ _ E) in H
      | rewrite (check_clock_gettime_boot _ _ _ _ _ E) in H ];
      exact (check_monotone_read_ok_ret0 _ _ _ _ _ _ _ _ _ _ Hw H).
  - left. split; [reflexivity|].
    apply (check_clock_gettime_complete_unmodeled _ _ _ _ (mkEffect (Z_to_bv 64 0) [] [])) in H.
    destruct Hid as [E|[E|E]];
      [ rewrite (check_clock_gettime_mono _ _ _ _ _ E) in H
      | rewrite (check_clock_gettime_raw _ _ _ _ _ E) in H
      | rewrite (check_clock_gettime_boot _ _ _ _ _ E) in H ];
      rewrite E; exact (check_monotone_read_unmodeled_env _ _ _ _ _ _ _ _ Hw H).
Qed.

(** A reading of [bs] that [monotone_ok_b] admitted against [last] and
    [age], recorded by a [save] that sets [last] to it and [age] by
    [State.clock_age_read], as numbers. *)
Local Lemma monotone_count : forall (last age : Model -> word) save m bs,
  monotone_ok_b bs (last m) (age m) = true ->
  last (save (Z_to_bv 64 (timespec_ns bs)) m) = Z_to_bv 64 (timespec_ns bs) ->
  age (save (Z_to_bv 64 (timespec_ns bs)) m)
    = clock_age_read (last m) (Z_to_bv 64 (timespec_ns bs)) (age m) ->
  length bs = 16%nat
  /\ bv_unsigned (last (save (Z_to_bv 64 (timespec_ns bs)) m)) = timespec_ns bs
  /\ bv_unsigned (age (save (Z_to_bv 64 (timespec_ns bs)) m))
     = (if (bv_unsigned (last m) <? timespec_ns bs)%Z then 0%Z
        else if (bv_unsigned (age m) <? 2 ^ 32)%Z then (bv_unsigned (age m) + 1)%Z
        else bv_unsigned (age m))
  /\ ((2 ^ 32 <= bv_unsigned (age m))%Z -> (bv_unsigned (last m) < KTIME_MAX)%Z ->
      (bv_unsigned (last m) < timespec_ns bs)%Z).
Proof.
  intros last age save m bs Hok Hl Ha.
  destruct (monotone_ok_b_spec _ _ _ Hok) as [Hts Hspin].
  destruct (timespec_ok_b_spec _ _ Hts) as (Hlen & _ & _ & Hv).
  split; [exact Hlen|]. split; [rewrite Hl; exact Hv|]. split.
  - rewrite Ha. unfold clock_age_read, clock_age_rise, clock_age_cap. rewrite Hv.
    destruct (bv_unsigned (last m) <? timespec_ns bs)%Z; [reflexivity|].
    destruct (bv_unsigned (age m) <? 2 ^ 32)%Z eqn:E; [|reflexivity].
    apply Z.ltb_lt in E. pose proof (bv_unsigned_in_range 64 (age m)).
    apply bv64_small. lia.
  - intros Hc Hk. apply Hspin. unfold clock_spin_due_b, clock_age_cap.
    apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; assumption.
Qed.

(** A SUCCESSFUL READ OF 1, 4 OR 7 IS COUNTED: the clock's [clock_age]
    restarts at 0 where the reading rose, and otherwise goes up by one
    below 2^32 and stays from there; and where the count was 2^32 or
    more and the clock below [KTIME_MAX], the reading rose. *)
Theorem clock_gettime_count : forall clkid tp i m eff m' evs,
  mono_clock_id (bv_unsigned clkid) ->
  clock_gettime_spec clkid tp i m (Ok eff m' evs) ->
  eff_ret eff = Z_to_bv 64 0 ->
  let cid := bv_unsigned clkid in
  exists bs, eff = mkEffect (Z_to_bv 64 0) [(tp, bs)] []
    /\ length bs = 16%nat
    /\ clock_last m' cid = timespec_ns bs
    /\ clock_age m' cid
       = (if (clock_last m cid <? timespec_ns bs)%Z then 0%Z
          else if (clock_age m cid <? 2 ^ 32)%Z then (clock_age m cid + 1)%Z
          else clock_age m cid)
    /\ ((2 ^ 32 <= clock_age m cid)%Z -> (clock_last m cid < KTIME_MAX)%Z ->
        (clock_last m cid < timespec_ns bs)%Z).
Proof.
  intros clkid tp i m eff m' evs Hid H Hr cid. subst cid.
  apply check_clock_gettime_complete_ok in H.
  destruct Hid as [E|[E|E]];
    [ rewrite (check_clock_gettime_mono _ _ _ _ _ E) in H
    | rewrite (check_clock_gettime_raw _ _ _ _ _ E) in H
    | rewrite (check_clock_gettime_boot _ _ _ _ _ E) in H ];
    rewrite E.
  all: apply check_monotone_read_ok_inv in H.
  all: destruct H as [(-> & _ & _) | (bs & Heff & Hok & -> & _)];
         [exfalso; exact (efault_not_zero Hr)|].
  all: exists bs; split; [exact Heff|].
  - rewrite !clock_last_monotonic, !clock_age_monotonic.
    exact (monotone_count m_clock m_clock_age with_clock_read m bs Hok eq_refl eq_refl).
  - rewrite !clock_last_raw, !clock_age_raw.
    exact (monotone_count m_raw m_raw_age with_raw_read m bs Hok eq_refl eq_refl).
  - rewrite !clock_last_boot, !clock_age_boot.
    exact (monotone_count m_boot m_boot_age with_boot_read m bs Hok eq_refl eq_refl).
Qed.

(* =========================================================================
   A READ OF A MONOTONE CLOCK, AS A STEP
   ========================================================================= *)

(** [c] is at a call of [clock_gettime] (113) of clock [cid]: the process
    runs, and either an ecall is pending with 113, or nothing is pending,
    the instruction step declines and pc is the vDSO's clock_gettime
    entry, which [Run.sstep_vdso_call] answers with 113's specification.
    The clock is a0's low 32 bits ([Sys.Syscall.clockid32]), as the
    dispatcher reads it. *)
Definition clock_call (segs : list Segment) (cid : Z) (c : config) : Prop :=
  m_halted (cfg_model c) = None /\
  (ms_svc_pending (cfg_ms c) = Some (Z_to_bv 64 113) \/
   (ms_svc_pending (cfg_ms c) = None
    /\ mi_account_step segs (cfg_ms c) (cfg_model c) = MachineUnmodeled
    /\ vdso_entry_fn segs (ms_pc (cfg_ms c)) = Some VdsoClockGettime)) /\
  bv_unsigned (clockid32 (ms_gpr (cfg_ms c) 0)) = cid.

(** The step from [c] to [c'] is such a call that returns 0 to the
    program, and [bs] is what it left in the 16 bytes at a1. *)
Definition clock_read_step (segs : list Segment) (cid : Z) (c c' : config)
    (bs : list byte) : Prop :=
  clock_call segs cid c /\ (exists evs, sstep segs c evs (SNext c')) /\
  ms_svc_pending (cfg_ms c') = None /\ ms_gpr (cfg_ms c') 0 = Z_to_bv 64 0 /\
  copy_bytes_map (ms_read_byte (cfg_ms c')) (ms_gpr (cfg_ms c) 1) 16 = Some bs.

Local Lemma bv_add_small : forall (a : word) (n : Z),
  (0 <= n)%Z -> (bv_unsigned a + n < 2 ^ 64)%Z ->
  bv_unsigned (a + Z_to_bv 64 n) = (bv_unsigned a + n)%Z.
Proof.
  intros a n H0 H1. pose proof (bv_unsigned_in_range 64 a) as Ha.
  rewrite bv_add_unsigned, (bv64_small n) by lia. apply bv_wrap_small.
  unfold bv_modulus. cbn. lia.
Qed.

Local Lemma bv_add_one : forall a : word,
  (bv_unsigned a + 1 < 2 ^ 64)%Z -> bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z.
Proof.
  intros a H. pose proof (bv_unsigned_in_range 64 a) as Ha.
  rewrite bv_add_unsigned. change (bv_unsigned (1 : word)) with 1%Z.
  apply bv_wrap_small. unfold bv_modulus. cbn. lia.
Qed.

(** [write_to_mem] leaves every address outside the range it writes, when
    the range does not wrap. *)
Local Lemma write_to_mem_outside : forall bs (X : word -> option byte) (a y : word),
  (bv_unsigned a + Z.of_nat (length bs) < 2 ^ 64)%Z ->
  (bv_unsigned y < bv_unsigned a \/ bv_unsigned a + Z.of_nat (length bs) <= bv_unsigned y)%Z ->
  write_to_mem X a bs y = X y.
Proof.
  induction bs as [|b bs IH]; intros X a y Hw Hy; [reflexivity|].
  cbn [write_to_mem length] in *.
  rewrite IH by (rewrite bv_add_one by lia; lia).
  cbv beta. unfold bv_eqb.
  destruct (Z.eqb_spec (bv_unsigned y) (bv_unsigned a)); [exfalso; lia | reflexivity].
Qed.

(** ...and reads back the [k]-th byte it wrote at [a + k]. *)
Local Lemma write_to_mem_nth : forall bs (X : word -> option byte) (a : word) (k : nat),
  (bv_unsigned a + Z.of_nat (length bs) < 2 ^ 64)%Z -> (k < length bs)%nat ->
  write_to_mem X a bs (a + Z_to_bv 64 (Z.of_nat k)) = nth_error bs k.
Proof.
  induction bs as [|b bs IH]; intros X a k Hw Hk; [cbn in Hk; exfalso; lia|].
  cbn [write_to_mem length] in *.
  assert (Ha1 : bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z) by (apply bv_add_one; lia).
  destruct k as [|k].
  - rewrite write_to_mem_outside.
    + cbv beta. unfold bv_eqb. rewrite (bv_add_small a (Z.of_nat 0)) by lia.
      replace (bv_unsigned a + Z.of_nat 0)%Z with (bv_unsigned a) by lia.
      rewrite Z.eqb_refl. reflexivity.
    + rewrite Ha1. lia.
    + left. rewrite Ha1, (bv_add_small a (Z.of_nat 0)) by lia. lia.
  - replace (a + Z_to_bv 64 (Z.of_nat (S k))) with (a + 1 + Z_to_bv 64 (Z.of_nat k)).
    + cbn [nth_error]. apply IH; [rewrite Ha1; lia | lia].
    + apply bv_eq. rewrite (bv_add_small (a + 1) (Z.of_nat k)) by (rewrite ?Ha1; lia).
      rewrite (bv_add_small a (Z.of_nat (S k))) by lia. rewrite Ha1. lia.
Qed.

Local Lemma read_bytes_aux_written : forall bs (mp : word -> option byte) (a : word),
  (forall k, (k < length bs)%nat -> mp (a + Z_to_bv 64 (Z.of_nat k)) = nth_error bs k) ->
  (bv_unsigned a + Z.of_nat (length bs) < 2 ^ 64)%Z ->
  read_bytes_aux mp a (length bs) = Some bs.
Proof.
  induction bs as [|b bs IH]; intros mp a Hm Hw; [reflexivity|].
  cbn [read_bytes_aux length] in *.
  assert (Ha1 : bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z) by (apply bv_add_one; lia).
  assert (H0 : mp a = Some b).
  { specialize (Hm 0%nat ltac:(lia)).
    replace (a + Z_to_bv 64 (Z.of_nat 0)) with a in Hm; [exact Hm|].
    apply bv_eq. rewrite (bv_add_small a (Z.of_nat 0)) by lia. lia. }
  rewrite H0, IH; [reflexivity | | rewrite Ha1; lia].
  intros k Hk. specialize (Hm (S k) ltac:(lia)).
  replace (a + 1 + Z_to_bv 64 (Z.of_nat k)) with (a + Z_to_bv 64 (Z.of_nat (S k)));
    [exact Hm|].
  apply bv_eq. rewrite (bv_add_small (a + 1) (Z.of_nat k)) by (rewrite ?Ha1; lia).
  rewrite (bv_add_small a (Z.of_nat (S k))) by lia. rewrite Ha1. lia.
Qed.

(** THE BYTES A READ LEAVES ARE THE BYTES ITS EFFECT WROTE: a machine
    whose writable memory is [write_to_mem X tp bs], for 16 bytes [bs]
    at a [tp] [access_ok] admits, reads [bs] back at [tp]. *)
Local Lemma copy_bytes_written : forall (ms : machine_state) (X : word -> option byte) tp bs bs',
  ms_mem ms = write_to_mem X tp bs -> length bs = 16%nat ->
  copy_bytes_map (ms_read_byte ms) tp 16 = Some bs' -> bs' = bs.
Proof.
  intros ms X tp bs bs' Hm Hl H. unfold copy_bytes_map in H.
  destruct (access_okb tp 16) eqn:Ho; [|discriminate H].
  assert (Hw : (bv_unsigned tp + Z.of_nat (length bs) < 2 ^ 64)%Z).
  { unfold access_okb, TASK_SIZE in Ho. apply andb_true_iff in Ho as [_ Ho].
    apply Z.leb_le in Ho. rewrite Hl. lia. }
  rewrite read_bytes_map_eq in H.
  change (word_to_nat (Z_to_bv 64 16)) with 16%nat in H.
  rewrite <- Hl, read_bytes_aux_written in H; [injection H as <-; reflexivity | | exact Hw].
  intros k Hk. unfold ms_read_byte. rewrite Hm, (write_to_mem_nth bs X tp k Hw Hk).
  destruct (nth_error bs k) eqn:E; [reflexivity|].
  apply nth_error_None in E. exfalso. lia.
Qed.

Local Lemma gpr0_apply_effect : forall ms eff, ms_gpr (apply_effect ms eff) 0 = eff_ret eff.
Proof.
  intros ms eff. unfold ms_gpr, apply_effect, set_reg. cbv zeta.
  match goal with |- context [if ?b then _ else _] =>
    let v := eval vm_compute in b in change b with v end.
  cbv iota. cbn [ms_regs]. unfold Sem.reg_get.
  match goal with |- context [bvmap_get ?k' (bvmap_set ?k _ _)] =>
    replace k' with k by (apply bv_eq; reflexivity) end.
  rewrite bvmap_get_set_same. reflexivity.
Qed.

(** What the two routes leave: a0 is the effect's return, and the
    writable memory ends with the effect's writes. *)
Local Lemma gpr0_syscall_post : forall ms eff,
  ms_gpr (advance_past_svc (apply_effect ms eff)) 0 = eff_ret eff.
Proof. intros ms eff. exact (gpr0_apply_effect ms eff). Qed.

Local Lemma gpr0_vdso_set_pc : forall ms pc, ms_gpr (vdso_set_pc ms pc) 0 = ms_gpr ms 0.
Proof. reflexivity. Qed.

Local Lemma gpr0_vdso_post : forall segs ms md f eff,
  ms_gpr (vdso_post segs ms md f eff) 0 = eff_ret eff.
Proof.
  intros segs ms md f eff. unfold vdso_post. cbv zeta.
  rewrite gpr0_vdso_set_pc. apply gpr0_apply_effect.
Qed.

Local Lemma mem_syscall_post : forall ms eff,
  exists X, ms_mem (advance_past_svc (apply_effect ms eff)) = apply_writes X (eff_writes eff).
Proof.
  intros ms eff. eexists. unfold advance_past_svc, apply_effect. cbv zeta.
  cbn [ms_mem]. reflexivity.
Qed.

Local Lemma mem_vdso_post : forall segs ms md f eff,
  exists X, ms_mem (vdso_post segs ms md f eff) = apply_writes X (eff_writes eff).
Proof.
  intros segs ms md f eff. eexists. unfold vdso_post, vdso_set_pc, apply_effect. cbv zeta.
  cbn [ms_mem]. reflexivity.
Qed.

(** A READ STEP IS A SUCCESS OF 113'S SPECIFICATION, by either route:
    its effect returns 0, the model after the step keeps the
    specification's clocks and counts, and the writable memory ends with
    the effect's writes. *)
Lemma clock_read_step_spec : forall segs cid c c' bs,
  clock_read_step segs cid c c' bs ->
  exists eff m1 evs,
    clock_gettime_spec (clockid32 (ms_gpr (cfg_ms c) 0)) (ms_gpr (cfg_ms c) 1)
      (sys_input segs (cfg_ms c) (Z_to_bv 64 113)) (cfg_model c) (Ok eff m1 evs)
    /\ eff_ret eff = Z_to_bv 64 0
    /\ m_time (cfg_model c') = m_time m1
    /\ (exists X, ms_mem (cfg_ms c') = apply_writes X (eff_writes eff)).
Proof.
  intros segs cid [ms md] [ms' md'] bs ((Hh & Hpend & _) & (evs & Hs) & Hp' & Ha0 & _).
  cbn [cfg_ms cfg_model] in *.
  inversion Hs; subst.
  - (* an instruction *)
    destruct Hpend as [E | (_ & E & _)]; congruence.
  - (* a vDSO call *)
    destruct Hpend as [E | (_ & _ & E)]; [congruence|].
    match goal with
    | Hf : vdso_entry_fn _ _ = Some ?fn, Hn : vdso_fn_sysno ?fn = Some ?n,
      Hsp : syscall_spec _ _ (Ok ?eff ?m1 ?evs0),
      Hm : materialize_model_accesses ?m1 _ = Some ?m2 |- _ =>
        rewrite E in Hf; injection Hf as <-; cbn in Hn; injection Hn as <-;
        exists eff, m1, evs0;
        split; [exact (proj1 (syscall_spec_at_113 (sys_input segs ms (Z_to_bv 64 113)) md
                                (Ok eff m1 evs0) eq_refl) Hsp)|];
        split; [exact (eq_trans (eq_sym (gpr0_vdso_post _ _ _ _ _)) Ha0)|];
        split; [exact (materialize_model_accesses_time _ _ _ Hm)|];
        apply mem_vdso_post
    end.
  - (* a system call *)
    destruct Hpend as [E | (E & _)]; [|congruence].
    match goal with
    | Hx : ms_svc_pending ms = Some ?x8, Hsp : syscall_spec _ _ (Ok ?eff ?m1 ?evs0),
      Hm : materialize_model_accesses ?m1 _ = Some ?m2 |- _ =>
        rewrite E in Hx; injection Hx as <-;
        exists eff, m1, evs0;
        split; [exact (proj1 (syscall_spec_at_113 (sys_input segs ms (Z_to_bv 64 113)) md
                                (Ok eff m1 evs0) eq_refl) Hsp)|];
        split; [exact (eq_trans (eq_sym (gpr0_syscall_post ms eff)) Ha0)|];
        split; [exact (materialize_model_accesses_time _ _ _ Hm)|];
        apply mem_syscall_post
    end.
  - (* exit: the call stays pending *)
    destruct Hpend as [E | (E & _)]; congruence.
  - (* killed: the call stays pending *)
    destruct Hpend as [E | (E & _)]; congruence.
Qed.

(** A read step of 1, 4 or 7, as numbers: the reading [bs] is the new
    [clock_last], the count is [clock_gettime_count]'s, and at a count of
    2^32 or more below [KTIME_MAX] the reading rose. *)
Lemma clock_read_step_count : forall segs cid c c' bs,
  mono_clock_id cid -> clock_read_step segs cid c c' bs ->
  clock_last (cfg_model c') cid = timespec_ns bs
  /\ clock_age (cfg_model c') cid
     = (if (clock_last (cfg_model c) cid <? timespec_ns bs)%Z then 0%Z
        else if (clock_age (cfg_model c) cid <? 2 ^ 32)%Z
             then (clock_age (cfg_model c) cid + 1)%Z
        else clock_age (cfg_model c) cid)
  /\ ((2 ^ 32 <= clock_age (cfg_model c) cid)%Z ->
      (clock_last (cfg_model c) cid < KTIME_MAX)%Z ->
      (clock_last (cfg_model c) cid < timespec_ns bs)%Z).
Proof.
  intros segs cid c c' bs Hmono Hr.
  destruct (clock_read_step_spec _ _ _ _ _ Hr) as (eff & m1 & evs & Hsp & Hret & Ht & X & Hmem).
  destruct Hr as ((_ & _ & Hid) & _ & _ & _ & Hbs).
  subst cid.
  destruct (clock_gettime_count _ _ _ _ _ _ _ Hmono Hsp Hret)
    as (bs0 & -> & Hlen & Hl & Ha & Hs).
  cbn [eff_writes apply_writes] in Hmem.
  rewrite (copy_bytes_written _ _ _ _ _ Hmem Hlen Hbs).
  rewrite (clock_last_time _ _ _ Ht), (clock_age_time _ _ _ Ht).
  split; [exact Hl|]. split; [exact Ha | exact Hs].
Qed.

Lemma clock_age_nonneg : forall m cid, (0 <= clock_age m cid)%Z.
Proof.
  intros m cid. unfold clock_age.
  destruct (cid =? CLOCK_MONOTONIC_RAW)%Z; [|destruct (cid =? CLOCK_BOOTTIME)%Z];
    apply (proj1 (bv_unsigned_in_range _ _)).
Qed.

(** THE AGE LAW.  Every step leaves each [clock_age] at 0 or more, and a
    step that does not raise a clock's [clock_last] does not lower its
    [clock_age]; a successful read of 1, 4 or 7 that does not raise the
    clock raises its count by at least one while the count is below
    2^32.  The count is the model's own
    ([State.TimeState.timest_clock_age] and its twins): for each of
    ids 1, 4 and 7, every rise of the clock restarts it at 0, whether a
    read or a wait raised the clock ([sstep_clock_age_reset]), and the
    vDSO step and system call 113 share the one count, since both answer
    from [Kernel.Time.PosixTimers.clock_gettime_spec]
    ([Run.sstep_vdso_call]). *)
Theorem clock_age_law :
  (forall segs c evs c' cid, sstep segs c evs (SNext c') ->
     (0 <= clock_age (cfg_model c') cid)%Z /\
     ((clock_last (cfg_model c') cid <= clock_last (cfg_model c) cid)%Z ->
      (clock_age (cfg_model c) cid <= clock_age (cfg_model c') cid)%Z)) /\
  (forall segs cid c c' bs, mono_clock_id cid -> clock_read_step segs cid c c' bs ->
     (clock_age (cfg_model c) cid < 2 ^ 32)%Z ->
     (clock_last (cfg_model c') cid <= clock_last (cfg_model c) cid)%Z ->
     (clock_age (cfg_model c) cid + 1 <= clock_age (cfg_model c') cid)%Z).
Proof.
  split.
  - intros segs c evs c' cid Hs. split; [apply clock_age_nonneg|].
    exact (sstep_clock_age_keep _ _ _ _ cid Hs).
  - intros segs cid c c' bs Hid Hr Hlt Hle.
    destruct (clock_read_step_count _ _ _ _ _ Hid Hr) as (Hl & Ha & _).
    rewrite Ha. rewrite Hl in Hle.
    destruct (clock_last (cfg_model c) cid <? timespec_ns bs)%Z eqn:E;
      [apply Z.ltb_lt in E; lia|].
    destruct (clock_age (cfg_model c) cid <? 2 ^ 32)%Z eqn:E2; [lia|].
    apply Z.ltb_ge in E2. lia.
Qed.

(** THE SPIN LAW.  A successful read of 1, 4 or 7, by either route,
    whose [clock_age] is 2^32 or more returns a reading above
    [clock_last], unless [clock_last] is [KTIME_MAX], the largest reading
    below [CLOCK_NS_ENVELOPE]: 2^32 reads take at least 2^32
    instructions, and the model takes it that the clock moves by 1 ns
    or more in that many ([Kernel.Time.PosixTimers.clock_spin_due_b]). *)
Theorem clock_spin_law : forall segs cid c c' bs,
  mono_clock_id cid -> clock_read_step segs cid c c' bs ->
  (2 ^ 32 <= clock_age (cfg_model c) cid)%Z ->
  (clock_last (cfg_model c) cid < KTIME_MAX)%Z ->
  (clock_last (cfg_model c) cid < timespec_ns bs)%Z.
Proof.
  intros segs cid c c' bs Hid Hr. exact (proj2 (proj2 (clock_read_step_count _ _ _ _ _ Hid Hr))).
Qed.

(* =========================================================================
   THE LAWS FOR ANY STEP RELATION, AND A CONTROL FOR EACH
   ========================================================================= *)

(** The age, spin, bound and reset laws for a step relation [st] and a
    read relation [rd] on models, where [rd cid m m' r] is a step from
    [m] to [m'] that is a successful read of clock [cid] answering [r]
    ns.  At the model's own steps ([model_step], [model_read]) they are
    [clock_age_law], [clock_spin_law], [sstep_clock_bound] and
    [sstep_clock_age_reset].  Each also holds of the specification that
    sets its rule: the age and spin laws of
    [Kernel.Time.PosixTimers.clock_gettime_spec] ([gettime_age_law],
    [gettime_spin_law]), the bound and reset laws of
    [Kernel.Time.Hrtimer.clocks_after_timeout] ([wait_bound_law],
    [wait_reset_law]).  Each control below is that same specification
    with ONE rule changed -- the save that records a CLOCK_MONOTONIC
    reading, the count its gate reads, the saturation of a wait, the
    reset in a wait's CLOCK_MONOTONIC setter -- and the law is false of
    it.  So each law rests on the rule its control changes: it is not
    true of the model's specification whatever that rule says. *)
Definition age_law_of (st : Model -> Model -> Prop) (rd : Z -> Model -> Model -> Z -> Prop)
    : Prop :=
  (forall m m' cid, st m m' ->
     (0 <= clock_age m' cid)%Z /\
     ((clock_last m' cid <= clock_last m cid)%Z -> (clock_age m cid <= clock_age m' cid)%Z)) /\
  (forall cid m m' r, mono_clock_id cid -> rd cid m m' r -> (clock_age m cid < 2 ^ 32)%Z ->
     (clock_last m' cid <= clock_last m cid)%Z -> (clock_age m cid + 1 <= clock_age m' cid)%Z).

Definition spin_law_of (rd : Z -> Model -> Model -> Z -> Prop) : Prop :=
  forall cid m m' r, mono_clock_id cid -> rd cid m m' r -> (2 ^ 32 <= clock_age m cid)%Z ->
    (clock_last m cid < KTIME_MAX)%Z -> (clock_last m cid < r)%Z.

Definition bound_law_of (st : Model -> Model -> Prop) : Prop :=
  forall m m' cid, st m m' -> (clock_last m cid <= KTIME_MAX)%Z ->
    (clock_last m' cid <= KTIME_MAX)%Z.

Definition reset_law_of (st : Model -> Model -> Prop) : Prop :=
  forall m m' cid, st m m' -> (clock_last m cid < clock_last m' cid)%Z ->
    clock_age m' cid = 0%Z.

(** The model's steps, and its read steps, on models. *)
Definition model_step (m m' : Model) : Prop :=
  exists segs ms evs ms', sstep segs (mkCfg ms m) evs (SNext (mkCfg ms' m')).

Definition model_read (cid : Z) (m m' : Model) (r : Z) : Prop :=
  exists segs ms ms' bs,
    clock_read_step segs cid (mkCfg ms m) (mkCfg ms' m') bs /\ timespec_ns bs = r.

(** The steps of a specification [spec] of [clock_gettime]'s shape, and
    its reads: outcomes that write one timespec at [tp] and return 0. *)
Definition spec_step (spec : word -> word -> Sys SyscallEffect) (m m' : Model) : Prop :=
  exists clkid tp i eff evs, spec clkid tp i m (Ok eff m' evs).

Definition spec_read (spec : word -> word -> Sys SyscallEffect) (cid : Z) (m m' : Model)
    (r : Z) : Prop :=
  exists clkid tp i bs, bv_unsigned clkid = cid
    /\ spec clkid tp i m (Ok (mkEffect (Z_to_bv 64 0) [(tp, bs)] []) m' [])
    /\ timespec_ns bs = r.

(** The steps of a wait that ran out its timeout, by a function [f] of
    the timeout and the model. *)
Definition wait_step (f : Z -> Model -> Model) (m m' : Model) : Prop :=
  exists k, m' = f k m.

Corollary model_age_law : age_law_of model_step model_read.
Proof.
  split.
  - intros m m' cid (segs & ms & evs & ms' & Hs).
    exact (proj1 clock_age_law segs (mkCfg ms m) evs (mkCfg ms' m') cid Hs).
  - intros cid m m' r Hid (segs & ms & ms' & bs & Hr & _).
    exact (proj2 clock_age_law segs cid (mkCfg ms m) (mkCfg ms' m') bs Hid Hr).
Qed.

Corollary model_spin_law : spin_law_of model_read.
Proof.
  intros cid m m' r Hid (segs & ms & ms' & bs & Hr & <-).
  exact (clock_spin_law segs cid (mkCfg ms m) (mkCfg ms' m') bs Hid Hr).
Qed.

Corollary model_bound_law : bound_law_of model_step.
Proof.
  intros m m' cid (segs & ms & evs & ms' & Hs).
  exact (sstep_clock_bound segs (mkCfg ms m) evs (mkCfg ms' m') cid Hs).
Qed.

Corollary model_reset_law : reset_law_of model_step.
Proof.
  intros m m' cid (segs & ms & evs & ms' & Hs).
  exact (sstep_clock_age_reset segs (mkCfg ms m) evs (mkCfg ms' m') cid Hs).
Qed.

Lemma gettime_age_law : age_law_of (spec_step clock_gettime_spec) (spec_read clock_gettime_spec).
Proof.
  split.
  - intros m m' cid (clkid & tp & i & eff & evs & Hs).
    apply check_clock_gettime_complete_ok in Hs.
    destruct (check_clock_gettime_tf _ _ _ _ _ _ _ Hs) as [Hp _].
    split; [apply clock_age_nonneg|].
    exact (proj1 (proj2 (proj2 (time_post_clock _ _ Hp cid)))).
  - intros cid m m' r Hid (clkid & tp & i & bs & <- & Hs & <-) Hlt Hle.
    destruct (clock_gettime_count _ _ _ _ _ _ _ Hid Hs eq_refl)
      as (bs0 & Heff & _ & Hl & Ha & _).
    injection Heff as Hb. subst bs0.
    rewrite Ha. rewrite Hl in Hle.
    destruct (clock_last m (bv_unsigned clkid) <? timespec_ns bs)%Z eqn:E;
      [apply Z.ltb_lt in E; lia|].
    destruct (clock_age m (bv_unsigned clkid) <? 2 ^ 32)%Z eqn:E2; [lia|].
    apply Z.ltb_ge in E2. lia.
Qed.

Lemma gettime_spin_law : spin_law_of (spec_read clock_gettime_spec).
Proof.
  intros cid m m' r Hid (clkid & tp & i & bs & <- & Hs & <-).
  destruct (clock_gettime_count _ _ _ _ _ _ _ Hid Hs eq_refl)
    as (bs0 & Heff & _ & _ & _ & Hsp).
  injection Heff as Hb. subst bs0. exact Hsp.
Qed.

Lemma wait_bound_law : bound_law_of (wait_step clocks_after_timeout).
Proof.
  intros m m' cid (k & ->).
  exact (proj1 (proj2 (time_post_clock _ _ (proj1 (clocks_after_timeout_kept k m)) cid))).
Qed.

Lemma wait_reset_law : reset_law_of (wait_step clocks_after_timeout).
Proof.
  intros m m' cid (k & ->).
  exact (proj2 (proj2 (proj2 (time_post_clock _ _ (proj1 (clocks_after_timeout_kept k m)) cid)))).
Qed.

(** Where the controls are shown false: a model whose three clocks read
    [t] and whose CLOCK_MONOTONIC count is [a], every other count 0; a
    call [clock_gettime(CLOCK_MONOTONIC, 4096)] with those 16 bytes
    writable; and the reading of 0 ns. *)
Definition ctl_model (t a : Z) : Model :=
  let m := mkModel [] (mkVmMaps [] [] (Z_to_bv 64 0) (Z_to_bv 64 0) 0) IEof [] None None None in
  mkModelOf (m_fd m) (m_vm m) (m_io m) (m_fsys m) (m_proc m) (m_lim m)
    (mkTimeState (Z_to_bv 64 t) (Z_to_bv 64 t) (Z_to_bv 64 t) (Z_to_bv 64 0)
       (Z_to_bv 64 a) (Z_to_bv 64 0) (Z_to_bv 64 0)).

Definition ctl_input : SyscallInput :=
  mkInput (Z_to_bv 64 113)
    [Z_to_bv 64 1; Z_to_bv 64 4096; Z_to_bv 64 0; Z_to_bv 64 0; Z_to_bv 64 0; Z_to_bv 64 0]
    (fun _ => None)
    (fun a => if ((4096 <=? bv_unsigned a) && (bv_unsigned a <? 4112))%Z
              then Some (Z_to_bv 8 0) else None).

Definition ctl_ts0 : list byte := repeat (Z_to_bv 8 0) 16.

(** CONTROL for the age law: [clock_gettime_spec] with its CLOCK_MONOTONIC
    reading recorded by [State.with_clock], which does not count it, in
    place of [State.with_clock_read].  A reading of the recorded 0 ns at a
    count of 0 leaves the count at 0, where the law asks for 1. *)
Definition ctl_gettime_uncounted (clkid tp : word) : Sys SyscallEffect :=
  if Z.eqb (bv_unsigned clkid) CLOCK_MONOTONIC
  then monotone_read m_clock m_clock_age with_clock tp
  else clock_gettime_spec clkid tp.

Lemma ctl_age_law_fails :
  ~ age_law_of (spec_step ctl_gettime_uncounted) (spec_read ctl_gettime_uncounted).
Proof.
  intros [_ H].
  assert (Hs : ctl_gettime_uncounted (Z_to_bv 64 1) (Z_to_bv 64 4096) ctl_input (ctl_model 0 0)
                 (Ok (mkEffect (Z_to_bv 64 0) [(Z_to_bv 64 4096, ctl_ts0)] [])
                     (with_clock (Z_to_bv 64 (timespec_ns ctl_ts0)) (ctl_model 0 0)) [])).
  { apply (check_monotone_read_sound_ok m_clock m_clock_age with_clock).
    vm_compute. reflexivity. }
  assert (Hrd : spec_read ctl_gettime_uncounted CLOCK_MONOTONIC (ctl_model 0 0)
                  (with_clock (Z_to_bv 64 (timespec_ns ctl_ts0)) (ctl_model 0 0))
                  (timespec_ns ctl_ts0)).
  { exists (Z_to_bv 64 1), (Z_to_bv 64 4096), ctl_input, ctl_ts0.
    split; [reflexivity|]. split; [exact Hs | reflexivity]. }
  assert (Hc := H CLOCK_MONOTONIC (ctl_model 0 0)
                  (with_clock (Z_to_bv 64 (timespec_ns ctl_ts0)) (ctl_model 0 0))
                  (timespec_ns ctl_ts0) (or_introl eq_refl) Hrd).
  assert (E1 : clock_age (ctl_model 0 0) CLOCK_MONOTONIC = 0%Z) by (vm_compute; reflexivity).
  assert (E2 : clock_last (ctl_model 0 0) CLOCK_MONOTONIC = 0%Z) by (vm_compute; reflexivity).
  assert (E3 : clock_age (with_clock (Z_to_bv 64 (timespec_ns ctl_ts0)) (ctl_model 0 0))
                 CLOCK_MONOTONIC = 0%Z) by (vm_compute; reflexivity).
  assert (E4 : clock_last (with_clock (Z_to_bv 64 (timespec_ns ctl_ts0)) (ctl_model 0 0))
                 CLOCK_MONOTONIC = 0%Z) by (vm_compute; reflexivity).
  rewrite E1, E2, E3, E4 in Hc.
  assert (Hf : (0 + 1 <= 0)%Z) by (apply Hc; lia). lia.
Qed.

(** CONTROL for the spin law: [clock_gettime_spec] whose CLOCK_MONOTONIC
    gate reads a count of 0 whatever the model holds, so it never asks
    for a rise; the save still counts.  At a count of 2^32 it admits the
    recorded 0 ns again. *)
Definition ctl_gettime_ignores_count (clkid tp : word) : Sys SyscallEffect :=
  if Z.eqb (bv_unsigned clkid) CLOCK_MONOTONIC
  then monotone_read m_clock (fun _ => Z_to_bv 64 0) with_clock_read tp
  else clock_gettime_spec clkid tp.

Lemma ctl_spin_law_fails : ~ spin_law_of (spec_read ctl_gettime_ignores_count).
Proof.
  intros H.
  assert (Hs : ctl_gettime_ignores_count (Z_to_bv 64 1) (Z_to_bv 64 4096) ctl_input
                 (ctl_model 0 (2 ^ 32))
                 (Ok (mkEffect (Z_to_bv 64 0) [(Z_to_bv 64 4096, ctl_ts0)] [])
                     (with_clock_read (Z_to_bv 64 (timespec_ns ctl_ts0)) (ctl_model 0 (2 ^ 32)))
                     [])).
  { apply (check_monotone_read_sound_ok m_clock (fun _ => Z_to_bv 64 0) with_clock_read).
    vm_compute. reflexivity. }
  assert (Hrd : spec_read ctl_gettime_ignores_count CLOCK_MONOTONIC (ctl_model 0 (2 ^ 32))
                  (with_clock_read (Z_to_bv 64 (timespec_ns ctl_ts0)) (ctl_model 0 (2 ^ 32)))
                  (timespec_ns ctl_ts0)).
  { exists (Z_to_bv 64 1), (Z_to_bv 64 4096), ctl_input, ctl_ts0.
    split; [reflexivity|]. split; [exact Hs | reflexivity]. }
  assert (Hc := H CLOCK_MONOTONIC (ctl_model 0 (2 ^ 32))
                  (with_clock_read (Z_to_bv 64 (timespec_ns ctl_ts0)) (ctl_model 0 (2 ^ 32)))
                  (timespec_ns ctl_ts0) (or_introl eq_refl) Hrd).
  assert (E1 : clock_age (ctl_model 0 (2 ^ 32)) CLOCK_MONOTONIC = (2 ^ 32)%Z)
    by (vm_compute; reflexivity).
  assert (E2 : clock_last (ctl_model 0 (2 ^ 32)) CLOCK_MONOTONIC = 0%Z)
    by (vm_compute; reflexivity).
  assert (E3 : timespec_ns ctl_ts0 = 0%Z) by (vm_compute; reflexivity).
  rewrite E1, E2, E3 in Hc. unfold KTIME_MAX in Hc.
  assert (Hf : (0 < 0)%Z) by (apply Hc; lia). lia.
Qed.

(** CONTROL for the bound: [clocks_after_timeout] whose wait does not
    stop at [KTIME_MAX] ([Kernel.Time.Hrtimer.wait_clock] without its
    [Z.min]).  A wait of 1 ns from [KTIME_MAX] carries the clock past it. *)
Definition ctl_wait_clock_unsaturated (prev : word) (k : Z) : word :=
  Z_to_bv 64 (Z.max (bv_unsigned prev) (bv_unsigned prev + k)).

Definition ctl_clocks_after_unsaturated_timeout (k : Z) (m : Model) : Model :=
  with_boot (ctl_wait_clock_unsaturated (m_boot m) k)
    (with_raw (ctl_wait_clock_unsaturated (m_raw m) (k / 2))
       (with_clock (ctl_wait_clock_unsaturated (m_clock m) k) m)).

Lemma ctl_bound_law_fails : ~ bound_law_of (wait_step ctl_clocks_after_unsaturated_timeout).
Proof.
  intros H.
  assert (Hc := H (ctl_model KTIME_MAX 0)
                  (ctl_clocks_after_unsaturated_timeout 1 (ctl_model KTIME_MAX 0)) CLOCK_MONOTONIC
                  (ex_intro _ 1%Z eq_refl)).
  assert (E1 : clock_last (ctl_model KTIME_MAX 0) CLOCK_MONOTONIC = KTIME_MAX)
    by (vm_compute; reflexivity).
  assert (E2 : clock_last (ctl_clocks_after_unsaturated_timeout 1 (ctl_model KTIME_MAX 0))
                 CLOCK_MONOTONIC = (KTIME_MAX + 1)%Z) by (vm_compute; reflexivity).
  rewrite E1, E2 in Hc.
  assert (Hf : (KTIME_MAX + 1 <= KTIME_MAX)%Z) by (apply Hc; lia). lia.
Qed.

(** CONTROL for the reset: [clocks_after_timeout] whose CLOCK_MONOTONIC
    setter keeps the count where the clock rises ([State.with_clock]
    without [State.clock_age_rise]).  A wait of 1 ns from 0 at a count of
    1 raises the clock and leaves the count at 1. *)
Definition ctl_with_clock_keeping_count (t : word) (m : Model) : Model :=
  mkModelOf (m_fd m) (m_vm m) (m_io m) (m_fsys m) (m_proc m) (m_lim m)
    (mkTimeState t (m_raw m) (m_boot m) (m_real m) (m_clock_age m) (m_raw_age m)
       (m_boot_age m)).

Definition ctl_clocks_after_timeout_keeping_count (k : Z) (m : Model) : Model :=
  with_boot (wait_clock (m_boot m) k)
    (with_raw (wait_clock (m_raw m) (k / 2))
       (ctl_with_clock_keeping_count (wait_clock (m_clock m) k) m)).

Lemma ctl_reset_law_fails : ~ reset_law_of (wait_step ctl_clocks_after_timeout_keeping_count).
Proof.
  intros H.
  assert (Hlt : (clock_last (ctl_model 0 1) CLOCK_MONOTONIC
                 < clock_last (ctl_clocks_after_timeout_keeping_count 1 (ctl_model 0 1))
                     CLOCK_MONOTONIC)%Z) by (vm_compute; reflexivity).
  assert (Hc := H (ctl_model 0 1) (ctl_clocks_after_timeout_keeping_count 1 (ctl_model 0 1))
                  CLOCK_MONOTONIC (ex_intro _ 1%Z eq_refl) Hlt).
  vm_compute in Hc. discriminate Hc.
Qed.

(* =========================================================================
   THE WALL CLOCK
   ========================================================================= *)

(** A SUCCESSFUL CLOCK_REALTIME READ is recorded as [rt_last], whatever
    [rt_last] was: the reading is constrained by [realtime_ok_b] alone. *)
Theorem realtime_read_records : forall clkid tp i m eff m' evs,
  bv_unsigned clkid = CLOCK_REALTIME ->
  clock_gettime_spec clkid tp i m (Ok eff m' evs) ->
  eff_ret eff = Z_to_bv 64 0 ->
  exists bs, eff = mkEffect (Z_to_bv 64 0) [(tp, bs)] []
    /\ realtime_ok_b bs = true
    /\ rt_last m' = timespec_ns bs
    /\ time_post m m' /\ time_post m' m /\ evs = [].
Proof.
  intros clkid tp i m eff m' evs Hid H Hr.
  apply check_clock_gettime_complete_ok in H.
  unfold check_clock_gettime in H. rewrite Hid, Z.eqb_refl in H. cbv iota in H.
  apply check_realtime_read_ok_inv in H.
  destruct H as [(-> & _ & _) | (bs & Heff & Hok & -> & ->)];
    [exfalso; exact (efault_not_zero Hr)|].
  exists bs. split; [exact Heff|]. split; [exact Hok|].
  split.
  - unfold rt_last. rewrite m_real_with_real. apply bv64_small.
    unfold realtime_ok_b, CLOCK_NS_ENVELOPE in Hok.
    apply andb_true_iff in Hok as [_ Hlt]. apply Z.ltb_lt in Hlt.
    pose proof (timespec_ns_nonneg bs). lia.
  - split; [apply time_post_eq; reflexivity|].
    split; [apply time_post_eq; reflexivity | reflexivity].
Qed.

(** ...and a successful [gettimeofday] records its low end. *)
Theorem gettimeofday_records : forall tv tz i m eff m' evs,
  gettimeofday_spec tv tz i m (Ok eff m' evs) ->
  eff_ret eff = Z_to_bv 64 0 ->
  exists bs, eff = mkEffect (Z_to_bv 64 0) [(tv, bs)] []
    /\ timeval_ok_b bs = true
    /\ m' = with_real (Z_to_bv 64 (timeval_low_ns bs)) m /\ evs = [].
Proof.
  intros tv tz i m eff m' evs H Hr.
  apply check_gettimeofday_complete_ok in H.
  unfold check_gettimeofday in H.
  destruct (negb (w_is0 tz)); [discriminate H|].
  destruct (w_is0 tv); [discriminate H|].
  destruct (copy_bytes_map (in_wmem i) tv 16).
  2:{ destruct (negb (access_okb tv 8)); [|discriminate H].
      apply check_ret_only_ok_iff in H. destruct H as (-> & _ & _).
      exfalso. exact (efault_not_zero Hr). }
  destruct eff as [r ws zs us cs ci].
  destruct ws as [|[a bs] [|? ?]]; try discriminate H.
  destruct zs as [|? ?]; try discriminate H.
  destruct us as [|? ?]; try discriminate H.
  destruct cs as [|? ?]; try discriminate H.
  destruct ci as [|? ?]; try discriminate H.
  destruct (bv_eqb r (Z_to_bv 64 0) && bv_eqb a tv && timeval_ok_b bs) eqn:Hg;
    [|discriminate H].
  injection H as <- <-.
  apply andb_true_iff in Hg as [Hg Hok]. apply andb_true_iff in Hg as [Hr0 Ha].
  apply bv_eqb_eq in Hr0. apply bv_eqb_eq in Ha. subst.
  exists bs. repeat split; try reflexivity. exact Hok.
Qed.

(* =========================================================================
   THE WAIT LAW
   ========================================================================= *)

(** The return an accepted answer of [Fs.Select.pselect_answer] carries is
    the one its read-back choice names. *)
Lemma check_pselect_answer_ret : forall pa rd reads rec eff m m' evs,
  check_pselect_answer pa rd reads rec eff m = CheckOk m' evs ->
  fst (fst (pa_ans pa (Z.land (pa_und pa) (rd (eff_writes eff))))) = eff_ret eff.
Proof.
  intros pa rd reads rec [r' ws' zs us cs ks] m m' evs H.
  unfold check_pselect_answer in H.
  destruct zs as [|? ?]; [|discriminate H].
  destruct us as [|? ?]; [|discriminate H].
  destruct cs as [|? ?]; [|discriminate H].
  destruct (access_ranges_eqb ks reads); [|discriminate H].
  cbn [eff_writes eff_ret].
  destruct (pa_ans pa (Z.land (pa_und pa) (rd ws'))) as [[r ws] [[tsp [sec nsec]]|]];
    cbv beta iota in H |- *.
  - match type of H with context [if ?b then _ else _] => destruct b eqn:Hg end;
      [|discriminate H].
    apply andb_true_iff in Hg as [Hg _]. apply andb_true_iff in Hg as [Hr _].
    apply bv_eqb_eq in Hr. symmetry. exact Hr.
  - match type of H with context [if ?b then _ else _] => destruct b eqn:Hg end;
      [|discriminate H].
    apply andb_true_iff in Hg as [Hr _].
    apply bv_eqb_eq in Hr. symmetry. exact Hr.
Qed.

Local Lemma wait_ns_of_zero : forall i tsp sec nsec pa sel,
  pselect_timeout (in_mem i) tsp = PsToDeadline sec nsec ->
  fst (fst (pa_ans pa sel)) = Z_to_bv 64 0 ->
  pselect_wait_ns (pselect_timeout (in_mem i) tsp) pa sel = pselect_deadline_ns sec nsec.
Proof.
  intros i tsp sec nsec pa sel Ht Hz. rewrite Ht. unfold pselect_wait_ns.
  rewrite Hz. reflexivity.
Qed.

(** A PPOLL THAT RETURNED 0 AT A REAL DEADLINE OF [k] NANOSECONDS -- the
    expiry, [Fs.Select.pselect_finish] -- leaves the monotonic and boot
    clocks at [Z.max last (Z.min (last + k) KTIME_MAX)] and the raw clock
    at the same with [k / 2]: at least [k] (half for the raw clock) on,
    unless that passes [KTIME_MAX]. *)
Theorem ppoll_timeout_moves_the_clocks :
  forall ufds nfds tsp sig sigsetsize i m eff m' evs sec nsec,
  pselect_timeout (in_mem i) tsp = PsToDeadline sec nsec ->
  ppoll_spec ufds nfds tsp sig sigsetsize i m (Ok eff m' evs) ->
  eff_ret eff = Z_to_bv 64 0 ->
  let k := pselect_deadline_ns sec nsec in
  bv_unsigned (m_clock m')
    = Z.max (bv_unsigned (m_clock m)) (Z.min (bv_unsigned (m_clock m) + k) KTIME_MAX)
  /\ bv_unsigned (m_raw m')
    = Z.max (bv_unsigned (m_raw m)) (Z.min (bv_unsigned (m_raw m) + k / 2) KTIME_MAX)
  /\ bv_unsigned (m_boot m')
    = Z.max (bv_unsigned (m_boot m)) (Z.min (bv_unsigned (m_boot m) + k) KTIME_MAX).
Proof.
  intros ufds nfds tsp sig sigsetsize i m eff m' evs sec nsec Ht H Hr k.
  apply check_ppoll_complete_ok in H. unfold check_ppoll in H.
  destruct (ppoll_outcome i m ufds nfds tsp sig sigsetsize) as [pa|]; [|discriminate H].
  pose proof (check_pselect_answer_ret _ _ _ _ _ _ _ _ H) as Hret.
  apply check_pselect_answer_model in H. subst m'.
  unfold ppoll_rec, pselect_waited.
  rewrite (wait_ns_of_zero _ _ _ _ _ _ Ht (eq_trans Hret Hr)).
  destruct (clocks_after_timeout_values k
              (with_fds (ppoll_record (m_fds m) (pa_und pa)
                 (Z.land (pa_und pa) (ppoll_rd i m ufds nfds (eff_writes eff)))) m))
    as (Hc & Hra & Hb & _).
  split; [exact Hc|]. split; [exact Hra|exact Hb].
Qed.

Theorem pselect6_timeout_moves_the_clocks :
  forall n32 inp outp exp tsp sig i m eff m' evs sec nsec,
  pselect_timeout (in_mem i) tsp = PsToDeadline sec nsec ->
  pselect6_spec n32 inp outp exp tsp sig i m (Ok eff m' evs) ->
  eff_ret eff = Z_to_bv 64 0 ->
  m' = clocks_after_timeout (pselect_deadline_ns sec nsec) m.
Proof.
  intros n32 inp outp exp tsp sig i m eff m' evs sec nsec Ht H Hr.
  apply check_pselect6_complete_ok in H. unfold check_pselect6 in H.
  destruct (pselect6_outcome i m n32 inp outp exp tsp sig) as [pa|]; [|discriminate H].
  pose proof (check_pselect_answer_ret _ _ _ _ _ _ _ _ H) as Hret.
  apply check_pselect_answer_model in H. subst m'.
  unfold pselect_waited.
  rewrite (wait_ns_of_zero _ _ _ _ _ _ Ht (eq_trans Hret Hr)). reflexivity.
Qed.

(** A [nanosleep] that returned 0 ran out its whole request, as
    [timespec64_to_ktime] took it. *)
Theorem nanosleep_completed_moves_the_clocks : forall rqtp rmtp i m eff m' evs req,
  copy_bytes_map (in_mem i) rqtp 16 = Some req ->
  timespec_valid_b req = true ->
  nanosleep_spec rqtp rmtp i m (Ok eff m' evs) ->
  eff_ret eff = Z_to_bv 64 0 ->
  m' = clocks_after_timeout (timespec_ktime req) m.
Proof.
  intros rqtp rmtp i m eff m' evs req Hrq Hv H Hr.
  apply check_nanosleep_complete_ok in H. unfold check_nanosleep in H.
  rewrite Hrq in H. cbv iota in H. rewrite Hv in H. cbn [negb] in H.
  destruct eff as [r ws zs us cs ci]. cbn [eff_ret] in Hr. subst r.
  unfold check_copyins in H. cbn [eff_copyins] in H.
  destruct (access_ranges_eqb ci [(rqtp, 16%nat)]); cbv iota in H.
  2:{ destruct (w_is0 rmtp); [discriminate H|].
      destruct (copy_bytes_map (in_wmem i) rmtp 16); [discriminate H|].
      destruct (negb (access_okb rmtp 16)); discriminate H. }
  destruct (w_is0 rmtp); cbv iota in H.
  { destruct ws as [|? ?]; [|discriminate H].
    destruct zs as [|? ?]; [|discriminate H].
    destruct us as [|? ?]; [|discriminate H].
    destruct cs as [|? ?]; [|discriminate H].
    cbv iota in H. rewrite bv_eqb_refl in H. cbv iota in H.
    injection H as <- _. reflexivity. }
  destruct (copy_bytes_map (in_wmem i) rmtp 16) as [w|]; cbv iota in H.
  - destruct ws as [|[a rem] [|? ?]]; destruct zs as [|? ?]; destruct us as [|? ?];
      destruct cs as [|? ?]; try discriminate H.
    cbv iota in H. rewrite bv_eqb_refl in H. cbv iota in H.
    injection H as <- _. reflexivity.
  - destruct (negb (access_okb rmtp 16)); cbv iota in H; [|discriminate H].
    destruct ws as [|? ?]; [|discriminate H].
    destruct zs as [|? ?]; [|discriminate H].
    destruct us as [|? ?]; [|discriminate H].
    destruct cs as [|? ?]; [|discriminate H].
    cbv iota in H. rewrite bv_eqb_refl in H. cbv iota in H.
    injection H as <- _. reflexivity.
Qed.

Local Lemma epoll_pwait_outcome_not_zero :
  forall i m epfd events maxevents32 sigmask sigsetsize r,
  epoll_pwait_outcome i m epfd events maxevents32 sigmask sigsetsize = Some r ->
  r <> Z_to_bv 64 0.
Proof.
  intros i m epfd events maxevents32 sigmask sigsetsize r H.
  unfold epoll_pwait_outcome in H. cbv zeta in H.
  repeat match type of H with
         | context [match ?x with _ => _ end] => destruct x
         end;
    try discriminate H; injection H as <-;
    intro Hz; apply (f_equal bv_unsigned) in Hz; vm_compute in Hz; discriminate Hz.
Qed.

(** [epoll_pwait] NEVER RETURNS 0, so no step of it is a wait that ran
    out its timeout: no model state holds an epoll instance
    ([Fs.EventPoll]'s header; [epoll_create1] declines its success), so
    every call it answers is -EBADF, -EINVAL or -EFAULT, at once
    ([Fs.EventPoll.epoll_pwait_outcome]). *)
Theorem epoll_pwait_never_zero :
  forall epfd events maxevents32 sigmask sigsetsize i m eff m' evs,
  epoll_pwait_spec epfd events maxevents32 sigmask sigsetsize i m (Ok eff m' evs) ->
  eff_ret eff <> Z_to_bv 64 0.
Proof.
  intros epfd events maxevents32 sigmask sigsetsize i m eff m' evs H.
  apply check_epoll_pwait_complete_ok in H. unfold check_epoll_pwait in H.
  destruct (epoll_pwait_outcome i m epfd events maxevents32 sigmask sigsetsize) as [r|] eqn:Ho;
    [|discriminate H].
  apply check_ret_only_ok_iff in H. destruct H as (-> & _ & _). cbn [eff_ret].
  exact (epoll_pwait_outcome_not_zero _ _ _ _ _ _ _ _ Ho).
Qed.

(* =========================================================================
   THE LAUNCH
   ========================================================================= *)

(** EVERY RECORDED CLOCK STARTS AT 0, below 2^62 ns: the launch puts no
    uptime into the model, and the first reading may be anything a
    clock can show. *)
Theorem init_config_clocks : forall segs pc ph sp brk0 mbase rnd lim inp,
  let m := cfg_model (init_config segs pc ph sp brk0 mbase rnd lim inp) in
  (forall cid, clock_last m cid = 0%Z) /\ rt_last m = 0%Z
  /\ (forall cid, (clock_last m cid < 2 ^ 62)%Z).
Proof.
  intros segs pc ph sp brk0 mbase rnd lim inp m.
  assert (Hc : forall cid, clock_last m cid = 0%Z).
  { intros cid. unfold clock_last.
    destruct (cid =? CLOCK_MONOTONIC_RAW)%Z; [reflexivity|].
    destruct (cid =? CLOCK_BOOTTIME)%Z; reflexivity. }
  split; [exact Hc|]. split; [reflexivity|].
  intros cid. rewrite Hc. lia.
Qed.

(** EVERY COUNT STARTS AT 0. *)
Theorem init_config_ages : forall segs pc ph sp brk0 mbase rnd lim inp cid,
  clock_age (cfg_model (init_config segs pc ph sp brk0 mbase rnd lim inp)) cid = 0%Z.
Proof.
  intros segs pc ph sp brk0 mbase rnd lim inp cid. unfold clock_age.
  destruct (cid =? CLOCK_MONOTONIC_RAW)%Z; [reflexivity|].
  destruct (cid =? CLOCK_BOOTTIME)%Z; reflexivity.
Qed.

(** EVERY CLOCK A RUN FROM THE LAUNCH REACHES IS AT MOST [KTIME_MAX]:
    it starts at 0, and the step law keeps the bound. *)
Corollary star_init_clock_bound : forall segs pc ph sp brk0 mbase rnd lim inp tr c,
  star segs (init_config segs pc ph sp brk0 mbase rnd lim inp) tr c ->
  forall cid, (clock_last (cfg_model c) cid <= KTIME_MAX)%Z.
Proof.
  intros segs pc ph sp brk0 mbase rnd lim inp tr c H cid.
  apply (star_clock_bound _ _ _ _ H cid).
  destruct (init_config_clocks segs pc ph sp brk0 mbase rnd lim inp) as (Hc & _).
  rewrite Hc. unfold KTIME_MAX. lia.
Qed.

(** EVERY WALL-CLOCK READING THE MODEL ALLOWS IS AT LEAST THE LAUNCH'S
    [rt_last], which is 0.  Both fields are decoded unsigned, so a
    [tv_sec] with its sign bit set reads as at least 2^63 seconds and
    fails the envelope ([realtime_ok_b]) or [KTIME_SEC_MAX]
    ([timeval_ok_b]): a reading before 1970 is refused, and the signed
    and unsigned readings of an allowed one agree.  Linux gives none:
    every writer of the wall clock passes [timespec64_valid_settod]
    (include/linux/time64.h), which rejects a negative [tv_sec]
    ([PosixTimers.realtime_ok_b]'s note). *)
Lemma realtime_read_nonneg : forall bs,
  realtime_ok_b bs = true -> (0 <= timespec_ns bs < 2 ^ 63)%Z.
Proof.
  intros bs H. unfold realtime_ok_b, CLOCK_NS_ENVELOPE in H.
  apply andb_true_iff in H as [_ H]. apply Z.ltb_lt in H.
  pose proof (timespec_ns_nonneg bs). lia.
Qed.

Lemma gettimeofday_read_nonneg : forall bs,
  timeval_ok_b bs = true -> (0 <= timeval_low_ns bs < 2 ^ 63)%Z.
Proof.
  intros bs H. unfold timeval_ok_b, KTIME_SEC_MAX in H.
  apply andb_true_iff in H as [H Hs]. apply andb_true_iff in H as [_ Hf].
  apply Z.ltb_lt in Hf. apply Z.ltb_lt in Hs.
  destruct (tv_fields_nonneg bs) as [Hs0 Hf0].
  unfold timeval_low_ns. change (2 ^ 63)%Z with 9223372036854775808%Z. lia.
Qed.

(* =========================================================================
   THE SEND THAT FOLLOWS A POLLOUT
   ========================================================================= *)

(** A ppoll rewrites a stream end into the same end. *)
Local Lemma record_entry_stream_shape : forall fds und sel k id s st,
  exists st', ppoll_record_entry fds und sel k (FdStream id s st) = FdStream id s st'.
Proof.
  intros fds und sel k id s st. unfold ppoll_record_entry. cbv beta iota.
  destruct (stream_peer fds id s) as [[wfd wst]|]; cbv beta iota.
  - destruct (Z.testbit und (bv_unsigned wfd)); eexists; reflexivity.
  - destruct (Z.testbit und (bv_unsigned k)); [destruct (se_reset st)|]; eexists; reflexivity.
Qed.

Local Lemma stream_end_record : forall fds0 und sel fds id s k st,
  stream_end fds id s = Some (k, st) ->
  stream_end (map (fun p => (fst p, ppoll_record_entry fds0 und sel (fst p) (snd p))) fds) id s
  = Some (k, match ppoll_record_entry fds0 und sel k (FdStream id s st) with
             | FdStream _ _ st' => st'
             | _ => st
             end).
Proof.
  intros fds0 und sel fds id s k st. induction fds as [|[k0 e0] fds IH]; intros H;
    [discriminate H|].
  cbn [map fst snd].
  destruct e0;
    try (cbn [ppoll_record_entry stream_end] in H |- *; exact (IH H)).
  match goal with H : stream_end ((_, FdStream ?a ?b ?c) :: _) _ _ = _ |- _ =>
    rename a into id0, b into s0, c into st0 end.
  destruct (record_entry_stream_shape fds0 und sel k0 id0 s0 st0) as [st0' E0].
  rewrite E0. cbn [stream_end] in H |- *.
  destruct (bv_eqb id0 id && Bool.eqb s0 s)%bool eqn:Ec.
  - injection H as <- <-.
    apply andb_true_iff in Ec as [Ei Es]. apply bv_eqb_eq in Ei.
    apply Bool.eqb_prop in Es. subst id0 s0. rewrite E0. reflexivity.
  - exact (IH H).
Qed.

(** A PPOLL THAT ANSWERED A LIVE WRITER WRITABLE, inside the band where
    [unix_writable] turns on truesize, leaves on the writer's peer the
    [sk_sndbuf] it answered at. *)
Lemma ppoll_pollout_records : forall fds und sel id side k pst wfd wst,
  stream_peer fds id side = Some (k, pst) ->
  stream_peer fds id (negb side) = Some (wfd, wst) ->
  Z.testbit und (bv_unsigned wfd) = true -> Z.testbit sel (bv_unsigned wfd) = true ->
  stream_peer (ppoll_record fds und sel) id side
  = Some (k, se_set_room_shown pst (Some (se_sndbuf wst))).
Proof.
  intros fds und sel id side k pst wfd wst Hk Hw Hu Hs.
  unfold stream_peer in Hk |- *. unfold ppoll_record.
  rewrite (stream_end_record fds und sel fds id (negb side) k pst Hk).
  cbn [ppoll_record_entry]. rewrite Hw. cbv beta iota. rewrite Hu, Hs. reflexivity.
Qed.

(** An entry whose two [revents] differ, at a stream end with a live
    peer, is POLLOUT in the band: the peer holds data, and less than a
    quarter of this end's [sk_sndbuf] of it ([stream_poll_mask]). *)
Lemma revents_undecided_band : forall fds b ev lo hi id side wst k pst,
  ppoll_revents_of fds b ev = Some (lo, hi) -> lo <> hi ->
  fd_lookup fds (Z_to_bv 64 b) = Some (FdStream id side wst) ->
  stream_peer fds id side = Some (k, pst) ->
  (0 < se_rx_len pst)%Z /\ (4 * (se_rx_len pst + 1) <= se_sndbuf wst)%Z.
Proof.
  intros fds b ev lo hi id side wst k pst H Hne Hl Hp.
  unfold ppoll_revents_of in H.
  destruct (b <? 0)%Z; cbv iota in H.
  { injection H as <- <-. elim (Hne eq_refl). }
  rewrite Hl in H. cbv iota in H. unfold stream_poll_mask in H. rewrite Hp in H. cbv zeta in H.
  assert (Hq : (0 <= se_rx_len pst)%Z) by (unfold se_rx_len; lia).
  destruct (se_rx_len pst =? 0)%Z eqn:E0; cbv iota in H.
  { destruct (4 <=? se_sndbuf wst)%Z; cbv iota in H; injection H as <- <-; elim (Hne eq_refl). }
  destruct (se_sndbuf wst <? 4 * (se_rx_len pst + 1))%Z eqn:E4; cbv iota in H.
  { injection H as <- <-. elim (Hne eq_refl). }
  apply Z.eqb_neq in E0. apply Z.ltb_ge in E4. lia.
Qed.

Local Lemma revents_in : forall fds es cs b lo hi,
  ppoll_revents fds es = Some cs -> In (b, lo, hi) cs ->
  exists ev, ppoll_revents_of fds b ev = Some (lo, hi).
Proof.
  intros fds es. induction es as [|[fd ev] es IH]; intros cs b lo hi H Hin.
  - cbn [ppoll_revents] in H. injection H as <-. destruct Hin.
  - cbn [ppoll_revents] in H.
    destruct (ppoll_revents_of fds fd ev) as [[lo0 hi0]|] eqn:E; [|discriminate H].
    destruct (ppoll_revents fds es) as [cs0|]; [|discriminate H].
    injection H as <-. destruct Hin as [Heq | Hin].
    + injection Heq as -> -> ->. exists ev. exact E.
    + exact (IH cs0 b lo hi eq_refl Hin).
Qed.

Local Lemma undecided_differ : forall cs b, (0 <= b)%Z ->
  Z.testbit (ppoll_undecided cs) b = true -> exists lo hi, In (b, lo, hi) cs /\ lo <> hi.
Proof.
  induction cs as [|[[fd lo] hi] cs IH]; intros b Hb H.
  - cbn [ppoll_undecided] in H. rewrite Z.testbit_0_l in H. discriminate H.
  - cbn [ppoll_undecided] in H. rewrite Z.lor_spec in H.
    apply orb_true_iff in H. destruct H as [H|H].
    + destruct (Z.eqb lo hi) eqn:Elh; cbv iota in H;
        [rewrite Z.testbit_0_l in H; discriminate H|].
      rewrite Z.shiftl_1_l in H.
      destruct (Z.ltb_spec fd 0) as [Hneg|Hpos].
      * rewrite (Z.pow_neg_r 2 fd Hneg) in H. rewrite Z.testbit_0_l in H. discriminate H.
      * rewrite (Z.pow2_bits_eqb fd b Hpos) in H. apply Z.eqb_eq in H. subst b.
        exists lo, hi. split; [left; reflexivity | apply Z.eqb_neq; exact Elh].
    + destruct (IH b Hb H) as (lo' & hi' & Hin & Hd). exists lo', hi'.
      split; [right; exact Hin | exact Hd].
Qed.

Local Lemma scan_done_revents : forall i m ufds nfds cs,
  ppoll_scan i m ufds nfds = PpScanDone cs ->
  exists es, ppoll_revents (m_fds m) es = Some cs.
Proof.
  intros i m ufds nfds cs H. unfold ppoll_scan in H. cbv zeta in H.
  repeat (match type of H with
          | (if ?c then _ else _) = _ => destruct c; cbv iota in H; [discriminate H|]
          end).
  match type of H with context [read_bytes_map ?a ?b ?c] =>
    destruct (read_bytes_map a b c) as [bs|]; [|discriminate H] end.
  match type of H with context [ppoll_revents ?f ?e] =>
    destruct (ppoll_revents f e) as [cs0|] eqn:E; [|discriminate H] end.
  injection H as <-. eexists. exact E.
Qed.

(** A DESCRIPTOR A PPOLL LEFT UNDECIDED that is a stream end with a live
    peer was in the band when the call scanned it. *)
Theorem ppoll_undecided_band : forall i m ufds nfds tsp sig sigsetsize pa wfd id side wst k pst,
  ppoll_outcome i m ufds nfds tsp sig sigsetsize = Some pa ->
  Z.testbit (pa_und pa) (bv_unsigned wfd) = true ->
  fd_lookup (m_fds m) wfd = Some (FdStream id side wst) ->
  stream_peer (m_fds m) id side = Some (k, pst) ->
  (0 < se_rx_len pst)%Z /\ (4 * (se_rx_len pst + 1) <= se_sndbuf wst)%Z.
Proof.
  intros i m ufds nfds tsp sig sigsetsize pa wfd id side wst k pst H Hu Hl Hp.
  destruct (ppoll_outcome_und _ _ _ _ _ _ _ _ H) as [H0 | (cs & Hs & Hund)].
  { rewrite H0, Z.testbit_0_l in Hu. discriminate Hu. }
  rewrite Hund in Hu.
  destruct (undecided_differ cs (bv_unsigned wfd) (proj1 (bv_unsigned_in_range _ wfd)) Hu)
    as (lo & hi & Hin & Hne).
  destruct (scan_done_revents _ _ _ _ _ Hs) as (es & Hes).
  destruct (revents_in _ _ _ _ _ _ Hes Hin) as (ev & Hev).
  refine (revents_undecided_band _ _ _ _ _ _ _ _ _ _ Hev Hne _ Hp).
  rewrite Z_to_bv_bv_unsigned. exact Hl.
Qed.

(** THE REFUSAL IS GONE where a ppoll has shown the writer room at a
    [sk_sndbuf] [s0] no larger than now, with less than [s0] queued. *)
Lemma stream_send_room_shown_no_refusal : forall kb q s s0,
  (s0 <= s)%Z -> (q < s0)%Z ->
  stream_send_full q s = false /\ stream_send_may_refuse kb q s (Some s0) = false.
Proof.
  intros kb q s s0 Hs Hq. split.
  - unfold stream_send_full. apply Z.leb_gt. lia.
  - unfold stream_send_may_refuse, stream_room_shown_b.
    rewrite (proj2 (Z.leb_le s0 s) Hs). rewrite !andb_false_r. reflexivity.
Qed.

Local Ltac ret_neq HE :=
  apply (f_equal bv_unsigned) in HE; vm_compute in HE; discriminate HE.

(** A NON-BLOCKING SEND ON AN END WHOSE PEER RECORDS A POLLOUT IS NOT
    REFUSED WITH -EAGAIN: every outcome the spec admits is another one. *)
Theorem stream_send_after_pollout_not_eagain :
  forall id side st nosignal n src ledger m i eff m' evs pfd pst s0,
  (0 <= n <= MAX_RW_COUNT)%Z ->
  stream_peer (m_fds m) id side = Some (pfd, pst) ->
  se_room_shown pst = Some s0 -> (s0 <= se_sndbuf st)%Z ->
  (se_rx_len pst < s0)%Z ->
  stream_send id side st true nosignal n src ledger m i m (Ok eff m' evs) ->
  eff_ret eff <> errno_ret EAGAIN.
Proof.
  intros id side st nosignal n src ledger m i eff m' evs pfd pst s0 Hn Hp Hr Hs Hq H HE.
  pose proof (check_stream_send_complete_ok _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Hn) H) as Hc.
  clear H. unfold check_stream_send in Hc. cbv zeta in Hc. rewrite Hp in Hc.
  cbv beta iota in Hc.
  destruct (stream_send_room_shown_no_refusal (m_kernel m) (se_rx_len pst) (se_sndbuf st) s0 Hs Hq)
    as [Hfull Href].
  destruct (se_shut_wr st); cbv iota in Hc.
  { destruct nosignal; cbv iota in Hc.
    - apply check_ret_only_ok_iff in Hc. destruct Hc as (Heff & _ & _). subst eff.
      ret_neq HE.
    - unfold check_sigpipe_write in Hc.
      destruct (sigpipe_declines m); cbv iota in Hc; [discriminate Hc|].
      apply check_ret_only_ok_iff in Hc. destruct Hc as (Heff & _ & _). subst eff.
      ret_neq HE. }
  destruct (Z.eqb n 0); cbv iota in Hc.
  { apply check_ret_only_ok_iff in Hc. destruct Hc as (Heff & _ & _). subst eff.
    ret_neq HE. }
  rewrite Hfull in Hc. cbv iota in Hc.
  match type of Hc with
  | (if negb ?b then _ else _) = _ => destruct (negb b); cbv iota in Hc; [discriminate Hc|]
  end.
  assert (HK : (bv_unsigned (errno_ret EAGAIN) <=? n)%Z = false).
  { apply Z.leb_gt.
    assert (E : bv_unsigned (errno_ret EAGAIN) = 18446744073709551605%Z)
      by (vm_compute; reflexivity).
    rewrite E. unfold MAX_RW_COUNT in Hn. lia. }
  rewrite HE, HK, Hr, Href in Hc. rewrite !andb_false_r, !andb_false_l in Hc.
  cbv iota in Hc. discriminate Hc.
Qed.

(** THE LAW AS A SEQUENCE: a ppoll answered the writer [wfd] writable
    in the band (its undecided set names [wfd], and its choice took
    POLLOUT, so [ppoll_pollout_records] left the room on the peer); the
    peer's queue is as the ppoll saw it; the writer's [sk_sndbuf] is no
    smaller.  Then a non-blocking send on [wfd] is not refused with
    -EAGAIN. *)
Theorem ppoll_pollout_then_send_not_eagain :
  forall ufds nfds tsp sig sigsetsize i0 m0 pa id side wfd wst k pst
         st nosignal n src ledger m i eff m' evs pfd pst1,
  ppoll_outcome i0 m0 ufds nfds tsp sig sigsetsize = Some pa ->
  Z.testbit (pa_und pa) (bv_unsigned wfd) = true ->
  fd_lookup (m_fds m0) wfd = Some (FdStream id side wst) ->
  stream_peer (m_fds m0) id side = Some (k, pst) ->
  stream_peer (m_fds m) id side = Some (pfd, pst1) ->
  se_rx pst1 = se_rx pst -> se_room_shown pst1 = Some (se_sndbuf wst) ->
  (se_sndbuf wst <= se_sndbuf st)%Z ->
  (0 <= n <= MAX_RW_COUNT)%Z ->
  stream_send id side st true nosignal n src ledger m i m (Ok eff m' evs) ->
  eff_ret eff <> errno_ret EAGAIN.
Proof.
  intros ufds nfds tsp sig sigsetsize i0 m0 pa id side wfd wst k pst
         st nosignal n src ledger m i eff m' evs pfd pst1 Ho Hu Hl Hp0 Hp Hrx Hr Hs Hn H.
  destruct (ppoll_undecided_band _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ho Hu Hl Hp0) as [_ Hb].
  refine (stream_send_after_pollout_not_eagain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hn Hp Hr Hs _ H).
  unfold se_rx_len in *. rewrite Hrx. lia.
Qed.
