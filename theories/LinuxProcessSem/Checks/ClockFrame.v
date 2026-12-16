(** * LinuxProcessSem.Checks.ClockFrame — what an accepted outcome does to a recorded clock
    Not part of the trusted specification: theorems ABOUT it.

    [check_syscall_time_frame]: every outcome the dispatcher accepts
    leaves each of the three recorded monotone clocks ([State.m_clock],
    [State.m_raw], [State.m_boot]) where it was or later, and not past
    [KTIME_MAX] if it was not; leaves its read count
    ([State.m_clock_age] and its twins) no lower where the clock did not
    rise, and at 0 where it rose; and leaves the recorded wall reading
    ([State.m_real]) alone unless the call read the wall clock
    ([realtime_input]).  Every arm is checked, as [Checks.KillFree]
    checks its gates: [checked_table_time] fails, and names the lemma it
    needs, on an arm added without one.  [Checks.ClockLaws] builds the
    laws a statement uses on it.

    Nothing here is assumed: no axiom, no admitted step. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase Fs State Monad Specs RiscvSemantics Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import
  ExecutableSpecs VmMapsDisjoint KillFree.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
Import ListNotations.
Open Scope bv_scope.

(* =========================================================================
   What a step may do to the clocks
   ========================================================================= *)

(** A syscall input that reads CLOCK_REALTIME: [clock_gettime] of clock
    0, or [gettimeofday]. *)
Definition realtime_input (i : SyscallInput) : bool :=
  (((bv_unsigned (in_sysno i) =? 113) && (bv_unsigned (clockid32 (in_arg i 0)) =? 0))
  || (bv_unsigned (in_sysno i) =? 169))%Z.

(** One recorded clock from [l], with read count [a], to [l'], with
    count [a']: not lower; not past [KTIME_MAX] if it was not; its count
    no lower where the clock did not rise, and 0 where it rose. *)
Definition clock_post (l a l' a' : word) : Prop :=
  (bv_unsigned l <= bv_unsigned l')%Z
  /\ ((bv_unsigned l <= KTIME_MAX)%Z -> (bv_unsigned l' <= KTIME_MAX)%Z)
  /\ ((bv_unsigned l' <= bv_unsigned l)%Z -> (bv_unsigned a <= bv_unsigned a')%Z)
  /\ ((bv_unsigned l < bv_unsigned l')%Z -> bv_unsigned a' = 0%Z).

(** [clock_post] of each of the three recorded monotone clocks. *)
Definition time_post (m m' : Model) : Prop :=
  clock_post (m_clock m) (m_clock_age m) (m_clock m') (m_clock_age m')
  /\ clock_post (m_raw m) (m_raw_age m) (m_raw m') (m_raw_age m')
  /\ clock_post (m_boot m) (m_boot_age m) (m_boot m') (m_boot_age m').

(** ...and the wall reading was not touched either. *)
Definition time_kept (m m' : Model) : Prop :=
  time_post m m' /\ m_real m' = m_real m.

Lemma clock_post_refl : forall l a, clock_post l a l a.
Proof. intros l a. unfold clock_post. repeat split; intros; lia. Qed.

Lemma time_post_refl : forall m, time_post m m.
Proof. intros m. split; [|split]; apply clock_post_refl. Qed.

Lemma time_post_eq : forall m m',
  m_clock m' = m_clock m -> m_raw m' = m_raw m -> m_boot m' = m_boot m ->
  m_clock_age m' = m_clock_age m -> m_raw_age m' = m_raw_age m ->
  m_boot_age m' = m_boot_age m ->
  time_post m m'.
Proof.
  intros m m' Hc Hr Hb Hca Hra Hba. unfold time_post.
  rewrite Hc, Hr, Hb, Hca, Hra, Hba. split; [|split]; apply clock_post_refl.
Qed.

Lemma time_kept_same : forall m m', m_time m' = m_time m -> time_kept m m'.
Proof.
  intros m m' H. split.
  - apply time_post_eq;
      unfold m_clock, m_raw, m_boot, m_clock_age, m_raw_age, m_boot_age;
      rewrite H; reflexivity.
  - unfold m_real. rewrite H. reflexivity.
Qed.

(** A clock moved from [l] to [t] the way every writer moves it: not
    lower, and not past [KTIME_MAX] if it was not. *)
Definition clock_step_ok (l t : word) : Prop :=
  (bv_unsigned l <= bv_unsigned t)%Z
  /\ ((bv_unsigned l <= KTIME_MAX)%Z -> (bv_unsigned t <= KTIME_MAX)%Z).

(** A count that restarts where the clock rose and is otherwise at least
    [a]. *)
Lemma clock_post_rise : forall l t a a2,
  clock_step_ok l t -> (bv_unsigned a <= bv_unsigned a2)%Z ->
  clock_post l a t (clock_age_rise l t a2).
Proof.
  intros l t a a2 [Hle Hb] Ha. unfold clock_post, clock_age_rise.
  destruct (bv_unsigned l <? bv_unsigned t)%Z eqn:E.
  - apply Z.ltb_lt in E. split; [exact Hle|]. split; [exact Hb|].
    split; [intros; lia | intros _; reflexivity].
  - apply Z.ltb_ge in E. split; [exact Hle|]. split; [exact Hb|].
    split; [intros _; exact Ha | intros; lia].
Qed.

Lemma clock_age_count_ge : forall age,
  (bv_unsigned age <= bv_unsigned (if (bv_unsigned age <? clock_age_cap)%Z
                                   then Z_to_bv 64 (bv_unsigned age + 1) else age))%Z.
Proof.
  intros age. destruct (bv_unsigned age <? clock_age_cap)%Z eqn:E; [|lia].
  apply Z.ltb_lt in E. unfold clock_age_cap in E.
  pose proof (bv_unsigned_in_range 64 age).
  rewrite Z_to_bv_unsigned, bv_wrap_small; [lia|].
  unfold bv_modulus. cbn. lia.
Qed.

Lemma clock_post_read : forall l t a,
  clock_step_ok l t -> clock_post l a t (clock_age_read l t a).
Proof.
  intros l t a H. apply clock_post_rise; [exact H | apply clock_age_count_ge].
Qed.

(** What each clock setter does to [time_post], given how it moves its
    clock. *)
Lemma time_post_with_clock : forall t m,
  clock_step_ok (m_clock m) t -> time_post m (with_clock t m).
Proof.
  intros t m H. unfold time_post. autorewrite with model.
  split; [apply clock_post_rise; [exact H | lia]|].
  split; apply clock_post_refl.
Qed.

Lemma time_post_with_raw : forall t m,
  clock_step_ok (m_raw m) t -> time_post m (with_raw t m).
Proof.
  intros t m H. unfold time_post. autorewrite with model.
  split; [apply clock_post_refl|].
  split; [apply clock_post_rise; [exact H | lia] | apply clock_post_refl].
Qed.

Lemma time_post_with_boot : forall t m,
  clock_step_ok (m_boot m) t -> time_post m (with_boot t m).
Proof.
  intros t m H. unfold time_post. autorewrite with model.
  split; [apply clock_post_refl|].
  split; [apply clock_post_refl | apply clock_post_rise; [exact H | lia]].
Qed.

Lemma time_post_with_clock_read : forall t m,
  clock_step_ok (m_clock m) t -> time_post m (with_clock_read t m).
Proof.
  intros t m H. unfold time_post. autorewrite with model.
  split; [apply clock_post_read; exact H|].
  split; apply clock_post_refl.
Qed.

Lemma time_post_with_raw_read : forall t m,
  clock_step_ok (m_raw m) t -> time_post m (with_raw_read t m).
Proof.
  intros t m H. unfold time_post. autorewrite with model.
  split; [apply clock_post_refl|].
  split; [apply clock_post_read; exact H | apply clock_post_refl].
Qed.

Lemma time_post_with_boot_read : forall t m,
  clock_step_ok (m_boot m) t -> time_post m (with_boot_read t m).
Proof.
  intros t m H. unfold time_post. autorewrite with model.
  split; [apply clock_post_refl|].
  split; [apply clock_post_refl | apply clock_post_read; exact H].
Qed.

(* =========================================================================
   Arithmetic of the readings
   ========================================================================= *)

Local Lemma le_bytes_nonneg : forall bs, (0 <= bytes_le_to_Z bs)%Z.
Proof.
  induction bs as [|b bs IH]; cbn; [lia|].
  apply Z.lor_nonneg. split.
  - pose proof (bv_unsigned_in_range _ b). lia.
  - apply Z.shiftl_nonneg. exact IH.
Qed.

(** Both fields of a [struct __kernel_timespec] or [struct timeval] are
    decoded unsigned ([Uapi.tv_sec_of]). *)
Lemma tv_fields_nonneg : forall bs, (0 <= tv_sec_of bs)%Z /\ (0 <= tv_frac_of bs)%Z.
Proof. intro bs. split; apply le_bytes_nonneg. Qed.

Lemma timespec_ns_nonneg : forall bs, (0 <= timespec_ns bs)%Z.
Proof.
  intro bs. unfold timespec_ns. destruct (tv_fields_nonneg bs). lia.
Qed.

Lemma bv64_small : forall z, (0 <= z < 2 ^ 64)%Z -> bv_unsigned (Z_to_bv 64 z) = z.
Proof.
  intros z Hz.
  rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; cbn; lia).
  reflexivity.
Qed.

(** What [timespec_ok_b] says of a reading, as numbers. *)
Lemma timespec_ok_b_spec : forall bs prev,
  timespec_ok_b bs prev = true ->
  length bs = 16%nat /\ (tv_frac_of bs < 1000000000)%Z
  /\ (bv_unsigned prev <= timespec_ns bs < 2 ^ 63)%Z
  /\ bv_unsigned (Z_to_bv 64 (timespec_ns bs)) = timespec_ns bs.
Proof.
  intros bs prev H. unfold timespec_ok_b, CLOCK_NS_ENVELOPE in H.
  apply andb_true_iff in H as [H H4]. apply andb_true_iff in H as [H H3].
  apply andb_true_iff in H as [H1 H2].
  apply Nat.eqb_eq in H1. apply Z.ltb_lt in H2. apply Z.leb_le in H3.
  apply Z.ltb_lt in H4.
  pose proof (timespec_ns_nonneg bs).
  split; [exact H1|]. split; [exact H2|]. split; [lia|].
  apply bv64_small. lia.
Qed.

(** What [monotone_ok_b] says of a reading, as numbers: [timespec_ok_b]'s
    facts, and a rise where the read count says the reading must
    advance. *)
Lemma monotone_ok_b_spec : forall bs prev age,
  monotone_ok_b bs prev age = true ->
  timespec_ok_b bs prev = true
  /\ (clock_spin_due_b prev age = true -> (bv_unsigned prev < timespec_ns bs)%Z).
Proof.
  intros bs prev age H. unfold monotone_ok_b in H.
  apply andb_true_iff in H as [Hts Hs]. split; [exact Hts|].
  intros Hd. rewrite Hd in Hs. cbn [negb orb] in Hs. apply Z.ltb_lt. exact Hs.
Qed.

(** A reading moves its clock as every writer does. *)
Lemma monotone_read_step_ok : forall bs prev age,
  monotone_ok_b bs prev age = true -> clock_step_ok prev (Z_to_bv 64 (timespec_ns bs)).
Proof.
  intros bs prev age H. destruct (monotone_ok_b_spec _ _ _ H) as [Hts _].
  destruct (timespec_ok_b_spec _ _ Hts) as (_ & _ & Hle & Hv).
  unfold clock_step_ok. rewrite Hv. unfold KTIME_MAX. split; [lia | intros _; lia].
Qed.

Lemma wait_clock_value : forall prev k,
  bv_unsigned (wait_clock prev k)
  = Z.max (bv_unsigned prev) (Z.min (bv_unsigned prev + k) KTIME_MAX).
Proof.
  intros prev k. unfold wait_clock. apply bv64_small.
  pose proof (bv_unsigned_in_range 64 prev). unfold KTIME_MAX, bv_modulus in *.
  cbn in *. lia.
Qed.

Lemma wait_clock_ge : forall prev k,
  (bv_unsigned prev <= bv_unsigned (wait_clock prev k))%Z.
Proof. intros prev k. rewrite wait_clock_value. lia. Qed.

Lemma wait_clock_step_ok : forall prev k, clock_step_ok prev (wait_clock prev k).
Proof.
  intros prev k. unfold clock_step_ok. rewrite wait_clock_value.
  split; [lia | intros; lia].
Qed.

Lemma nanosleep_clock_step_ok : forall prev req rem,
  clock_step_ok prev (nanosleep_clock prev req rem).
Proof.
  intros prev req rem. unfold clock_step_ok, nanosleep_clock.
  pose proof (bv_unsigned_in_range 64 prev).
  pose proof (timespec_ns_nonneg rem).
  rewrite bv64_small; [split; [lia | intros; lia]|].
  unfold KTIME_MAX, bv_modulus in *. cbn in *. lia.
Qed.

(** The three clocks after a wait that ran out [k], as numbers: exactly
    [Kernel.Time.Hrtimer.clocks_after_timeout]'s saturating sums. *)
Lemma clocks_after_timeout_values : forall k m,
  bv_unsigned (m_clock (clocks_after_timeout k m))
    = Z.max (bv_unsigned (m_clock m)) (Z.min (bv_unsigned (m_clock m) + k) KTIME_MAX)
  /\ bv_unsigned (m_raw (clocks_after_timeout k m))
    = Z.max (bv_unsigned (m_raw m)) (Z.min (bv_unsigned (m_raw m) + k / 2) KTIME_MAX)
  /\ bv_unsigned (m_boot (clocks_after_timeout k m))
    = Z.max (bv_unsigned (m_boot m)) (Z.min (bv_unsigned (m_boot m) + k) KTIME_MAX)
  /\ m_real (clocks_after_timeout k m) = m_real m.
Proof.
  intros k m. unfold clocks_after_timeout.
  split; [exact (wait_clock_value (m_clock m) k)|].
  split; [exact (wait_clock_value (m_raw m) (k / 2))|].
  split; [exact (wait_clock_value (m_boot m) k)|reflexivity].
Qed.

Lemma clocks_after_timeout_kept : forall k m, time_kept m (clocks_after_timeout k m).
Proof.
  intros k m. split; [|reflexivity].
  unfold clocks_after_timeout, time_post. autorewrite with model.
  split; [apply clock_post_rise; [apply wait_clock_step_ok | lia]|].
  split; (apply clock_post_rise; [apply wait_clock_step_ok | lia]).
Qed.

(** An interrupted [nanosleep] that reported its remainder: CLOCK_MONOTONIC
    and CLOCK_BOOTTIME move by [nanosleep_clock], the raw clock stays. *)
Lemma nanosleep_interrupted_kept : forall req rem m,
  time_kept m (with_boot (nanosleep_clock (m_boot m) req rem)
                 (with_clock (nanosleep_clock (m_clock m) req rem) m)).
Proof.
  intros req rem m. split; [|reflexivity]. unfold time_post. autorewrite with model.
  split; [apply clock_post_rise; [apply nanosleep_clock_step_ok | lia]|].
  split; [apply clock_post_refl|].
  apply clock_post_rise; [apply nanosleep_clock_step_ok | lia].
Qed.

(* =========================================================================
   The model functions an arm builds its result with, read for the clocks
   ========================================================================= *)

Lemma m_time_forget_vm_ranges : forall rs m,
  m_time (forget_vm_ranges rs m) = m_time m.
Proof.
  induction rs as [|[a n] rs IH]; intros m; [reflexivity|].
  cbn [forget_vm_ranges]. rewrite IH. reflexivity.
Qed.

Lemma m_time_with_brk_next : forall m req r,
  m_time (with_brk_next m req r) = m_time m.
Proof.
  intros m req r. unfold with_brk_next. cbv zeta.
  rewrite m_time_forget_vm_ranges. reflexivity.
Qed.

Lemma m_time_with_mmap_backing : forall flags a n m,
  m_time (with_mmap_backing flags a n m) = m_time m.
Proof.
  intros flags a n m. unfold with_mmap_backing.
  destruct (mmap_noreserve_b flags); reflexivity.
Qed.

Lemma m_time_with_mmap_replacement : forall flags a n m,
  m_time (with_mmap_replacement flags a n m) = m_time m.
Proof.
  intros flags a n m. unfold with_mmap_replacement.
  rewrite m_time_with_mmap_backing. reflexivity.
Qed.

Lemma m_time_raise_sigpipe : forall m, m_time (raise_sigpipe m) = m_time m.
Proof.
  intros m. unfold raise_sigpipe.
  destruct (negb (m_sigpipe_default m)); [reflexivity|].
  destruct (sigpipe_blocked (m_sigmask m)); reflexivity.
Qed.

Lemma m_time_sigmask_deliver_model : forall new m,
  m_time (sigmask_deliver_model new m) = m_time m.
Proof.
  intros new m. unfold sigmask_deliver_model.
  destruct (m_sigabrt_pending m && negb (sigabrt_blocked new))%bool; [reflexivity|].
  destruct (m_sigpipe_pending m && negb (sigpipe_blocked new))%bool; reflexivity.
Qed.

Lemma materialize_model_accesses_time : forall m accesses m',
  materialize_model_accesses m accesses = Some m' -> m_time m' = m_time m.
Proof.
  intros m accesses m' H. unfold materialize_model_accesses in H.
  destruct (materialize_accesses (m_vm_lazy m) (m_vm_materialized m)
              (vm_backing_used m) (vm_limit (m_vmmaps m)) accesses);
    [|discriminate H].
  injection H as <-. reflexivity.
Qed.

Lemma mi_account_step_time : forall segs ms model ms' model',
  mi_account_step segs ms model = MachineOk (ms', model') ->
  m_time model' = m_time model.
Proof.
  intros segs ms model ms' model' H. unfold mi_account_step in H.
  destruct (RiscvSemantics.step_accesses segs ms) as [report| |]; try discriminate H.
  destruct (materialize_model_accesses model (@accessed_ranges _ report)) as [m1|] eqn:E;
    [|discriminate H].
  injection H as _ <-. exact (materialize_model_accesses_time _ _ _ E).
Qed.


(* =========================================================================
   Every arm: the tactic, and the sub-checkers it does not open
   ========================================================================= *)

Ltac tf_close :=
  apply time_kept_same;
  rewrite ?m_time_forget_vm_ranges, ?m_time_with_brk_next, ?m_time_with_mmap_replacement,
    ?m_time_with_mmap_backing, ?m_time_raise_sigpipe, ?m_time_sigmask_deliver_model;
  reflexivity.

Lemma check_efault_or_tf : forall fb eff m m' evs,
  check_efault_or fb eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros fb eff m m' evs H. unfold check_efault_or in H.
  repeat kf_step H; tf_close.
Qed.

Lemma check_sigpipe_write_tf : forall eff m m' evs,
  check_sigpipe_write eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros eff m m' evs H. unfold check_sigpipe_write in H.
  repeat kf_step H; tf_close.
Qed.

Lemma check_sigpipe_writev_tf : forall reads eff m m' evs,
  check_sigpipe_writev reads eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros reads eff m m' evs H. unfold check_sigpipe_writev in H.
  repeat kf_step H; tf_close.
Qed.

Ltac tf_stream_base H :=
  first
  [ exact (check_efault_or_tf _ _ _ _ _ H)
  | exact (check_sigpipe_write_tf _ _ _ _ H) ].

Lemma check_stream_read_empty_tf : forall fd id side st nonblock eff m m' evs,
  check_stream_read_empty fd id side st nonblock eff m = CheckOk m' evs ->
  time_kept m m'.
Proof.
  intros fd id side st nonblock eff m m' evs H.
  unfold check_stream_read_empty, check_stream_read_reset in H. cbv beta iota zeta in H.
  repeat (kf_step H || tf_stream_base H); tf_close.
Qed.

Lemma check_stream_read_tf :
  forall fd id side st nonblock buf count i eff m m' evs,
  check_stream_read fd id side st nonblock buf count i eff m = CheckOk m' evs ->
  time_kept m m'.
Proof.
  intros fd id side st nonblock buf count i eff m m' evs H.
  unfold check_stream_read, check_stream_read_empty, check_stream_read_reset in H. cbv beta iota zeta in H.
  repeat (kf_step H || tf_stream_base H); tf_close.
Qed.

Lemma check_stream_send_tf :
  forall id side st nonblock nosignal n src ledger eff m m' evs,
  check_stream_send id side st nonblock nosignal n src ledger eff m = CheckOk m' evs ->
  time_kept m m'.
Proof.
  intros id side st nonblock nosignal n src ledger eff m m' evs H.
  unfold check_stream_send in H. cbv beta iota zeta in H.
  repeat (kf_step H || tf_stream_base H); tf_close.
Qed.

Lemma check_stream_write_tf :
  forall id side st nonblock nosignal buf count i eff m m' evs,
  check_stream_write id side st nonblock nosignal buf count i eff m = CheckOk m' evs ->
  time_kept m m'.
Proof.
  intros id side st nonblock nosignal buf count i eff m m' evs H.
  unfold check_stream_write in H. exact (check_stream_send_tf _ _ _ _ _ _ _ _ _ _ _ _ H).
Qed.

Ltac tf_stream H :=
  first
  [ exact (check_stream_read_tf _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (check_stream_read_empty_tf _ _ _ _ _ _ _ _ _ H)
  | exact (check_stream_write_tf _ _ _ _ _ _ _ _ _ _ _ _ H)
  | exact (check_stream_send_tf _ _ _ _ _ _ _ _ _ _ _ _ H) ].

Lemma check_rt_sigaction_sigpipe_tf : forall i act oact eff m m' evs,
  check_rt_sigaction_sigpipe i act oact eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i act oact eff m m' evs H.
  unfold check_rt_sigaction_sigpipe in H. cbv zeta in H.
  destruct (w_is0 act); cbv beta iota in H.
  { apply check_sigpipe_oact_write_model in H. subst m'. tf_close. }
  destruct (sigaction_struct (in_mem i) act) as [bs|]; cbv beta iota in H.
  2:{ apply check_ret_only_ok_iff in H. destruct H as (_ & -> & _). tf_close. }
  destruct (negb (Z.eqb (sigaction_field bs 0) SIG_DFL
                  || Z.eqb (sigaction_field bs 0) SIG_IGN)%bool);
    cbv beta iota in H; [discriminate|].
  destruct (Z.eqb (sigaction_field bs 0) SIG_DFL
            && sigpipe_hidden_pending_possible m)%bool;
    cbv beta iota in H; [discriminate|].
  apply check_copyins_after_ok_iff in H. destruct H as (_ & H).
  apply check_sigpipe_oact_write_model in H. subst m'. tf_close.
Qed.

Lemma check_open_result_tf : forall eff m mk m' evs,
  check_open_result eff m mk = CheckOk m' evs ->
  (forall fd, time_kept m (mk fd)) ->
  time_kept m m'.
Proof.
  intros eff m mk m' evs H Hmk.
  unfold check_open_result, check_new_fd_result in H.
  repeat kf_step H.
  all: first [ tf_close | exact (Hmk _) ].
Qed.

Lemma check_readv_imported_tf : forall i fd r iovs0 eff m m' evs,
  check_readv_imported i fd r iovs0 eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd r iovs0 eff m m' evs H.
  unfold check_readv_imported in H. cbv beta iota zeta in H.
  repeat (kf_step H
          || exact (check_efault_or_tf _ _ _ _ _ H)
          || tf_stream H
          || elim (check_readv_gap_frame _ _ H));
  tf_close.
Qed.

Ltac tf_done H :=
  first
  [ exact (check_efault_or_tf _ _ _ _ _ H)
  | exact (check_sigpipe_write_tf _ _ _ _ H)
  | exact (check_sigpipe_writev_tf _ _ _ _ _ H)
  | elim (check_readv_gap_frame _ _ H)
  | (apply check_nl_send_model in H; destruct H as (_ & [-> | (? & ->)]))
  | (apply check_nl_recv_model in H; destruct H as (_ & [-> | (? & ->)]))
  | tf_stream H
  | exact (check_readv_imported_tf _ _ _ _ _ _ _ _ H)
  | (refine (check_open_result_tf _ _ _ _ _ H _); intros ?; tf_close) ].

Ltac tf_frame H :=
  cbv beta iota zeta in H;
  repeat (kf_step H || tf_done H); tf_close.

(** [tkill] and [tgkill] answer only with the abort declaration set, and
    then they raise SIGABRT, which reaches the process state and not the
    clocks. *)
Lemma check_tkill_tf : forall pid sig eff m m' evs,
  check_tkill pid sig eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros pid sig eff m m' evs H.
  unfold check_tkill, check_tkill_self, check_send_sigabrt in H.
  tf_frame H.
Qed.

Lemma check_tgkill_tf : forall tgid pid sig eff m m' evs,
  check_tgkill tgid pid sig eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros tgid pid sig eff m m' evs H.
  unfold check_tgkill, check_tkill_self, check_send_sigabrt in H.
  tf_frame H.
Qed.

(* =========================================================================
   The arms that move a clock
   ========================================================================= *)

(** An accepted [check_monotone_read]: the -EFAULT that moves nothing, or
    a reading [monotone_ok_b] admits against [last] and [age], recorded
    by [save]. *)
Lemma check_monotone_read_ok_inv : forall last age save i tp eff m m' evs,
  check_monotone_read last age save i tp eff m = CheckOk m' evs ->
  (eff = mkEffect (errno_ret EFAULT) [] [] /\ m' = m /\ evs = [])
  \/ (exists bs, eff = mkEffect (Z_to_bv 64 0) [(tp, bs)] []
        /\ monotone_ok_b bs (last m) (age m) = true
        /\ m' = save (Z_to_bv 64 (timespec_ns bs)) m /\ evs = []).
Proof.
  intros last age save i tp [ret ws zs us cs copyins] m m' evs H.
  unfold check_monotone_read in H.
  destruct (negb (Z.ltb (bv_unsigned (last m)) CLOCK_NS_ENVELOPE)); [discriminate H|].
  destruct (copy_bytes_map (in_wmem i) tp 16).
  2:{ destruct (negb (access_okb tp 16)); [|discriminate H].
      apply check_ret_only_ok_iff in H. left. exact H. }
  destruct ws as [|[a bs] ws']; [discriminate|].
  destruct ws' as [|? ?]; [|discriminate].
  destruct zs as [|? ?]; [|discriminate].
  destruct us as [|? ?]; [|discriminate].
  destruct cs as [|? ?]; [|discriminate].
  destruct copyins as [|? ?]; [|discriminate].
  destruct (bv_eqb ret (Z_to_bv 64 0) && bv_eqb a tp
            && monotone_ok_b bs (last m) (age m)) eqn:Hok; [|discriminate].
  injection H as <- <-.
  apply andb_true_iff in Hok as [Hok1 Hts].
  apply andb_true_iff in Hok1 as [Hr Ha].
  apply bv_eqb_eq in Hr. apply bv_eqb_eq in Ha. subst.
  right. exists bs. repeat split; try reflexivity. exact Hts.
Qed.

(** The same for [check_realtime_read]: the -EFAULT, or a reading recorded
    in [m_real]. *)
Lemma check_realtime_read_ok_inv : forall i tp eff m m' evs,
  check_realtime_read i tp eff m = CheckOk m' evs ->
  (eff = mkEffect (errno_ret EFAULT) [] [] /\ m' = m /\ evs = [])
  \/ (exists bs, eff = mkEffect (Z_to_bv 64 0) [(tp, bs)] []
        /\ realtime_ok_b bs = true
        /\ m' = with_real (Z_to_bv 64 (timespec_ns bs)) m /\ evs = []).
Proof.
  intros i tp [ret ws zs us cs copyins] m m' evs H.
  unfold check_realtime_read in H.
  destruct (copy_bytes_map (in_wmem i) tp 16).
  2:{ destruct (negb (access_okb tp 16)); [|discriminate H].
      apply check_ret_only_ok_iff in H. left. exact H. }
  destruct ws as [|[a bs] ws']; [discriminate|].
  destruct ws' as [|? ?]; [|discriminate].
  destruct zs as [|? ?]; [|discriminate].
  destruct us as [|? ?]; [|discriminate].
  destruct cs as [|? ?]; [|discriminate].
  destruct copyins as [|? ?]; [|discriminate].
  destruct (bv_eqb ret (Z_to_bv 64 0) && bv_eqb a tp && realtime_ok_b bs) eqn:Hok;
    [|discriminate].
  injection H as <- <-.
  apply andb_true_iff in Hok as [Hok1 Hts].
  apply andb_true_iff in Hok1 as [Hr Ha].
  apply bv_eqb_eq in Hr. apply bv_eqb_eq in Ha. subst.
  right. exists bs. repeat split; try reflexivity. exact Hts.
Qed.

(** A per-call or CPU-time reading of [check_clock_gettime]: the -EFAULT,
    or one write, and the model as it was. *)
Local Lemma check_percall_ok_inv : forall (ok : list byte -> bool) i tp eff m m' evs,
  match copy_bytes_map (in_wmem i) tp 16 with
  | None =>
      if negb (access_okb tp 16)
      then check_ret_only eff (errno_ret EFAULT) m []
      else CheckUnmodeled
  | Some _ =>
      match eff with
      | mkEffectU r [(a, bs)] [] [] [] [] =>
          if bv_eqb r (Z_to_bv 64 0) && bv_eqb a tp && ok bs
          then CheckOk m []
          else CheckReject
      | _ => CheckReject
      end
  end = CheckOk m' evs -> m' = m /\ evs = [].
Proof.
  intros ok i tp [ret ws zs us cs copyins] m m' evs H.
  destruct (copy_bytes_map (in_wmem i) tp 16).
  2:{ destruct (negb (access_okb tp 16)); [|discriminate H].
      apply check_ret_only_ok_iff in H. destruct H as (_ & -> & ->). split; reflexivity. }
  destruct ws as [|[a bs] ws']; [discriminate|].
  destruct ws' as [|? ?]; [|discriminate].
  destruct zs as [|? ?]; [|discriminate].
  destruct us as [|? ?]; [|discriminate].
  destruct cs as [|? ?]; [|discriminate].
  destruct copyins as [|? ?]; [|discriminate].
  destruct (bv_eqb ret (Z_to_bv 64 0) && bv_eqb a tp && ok bs); [|discriminate].
  injection H as <- <-. split; reflexivity.
Qed.

Lemma check_clock_gettime_tf : forall i clkid tp eff m m' evs,
  check_clock_gettime i clkid tp eff m = CheckOk m' evs ->
  time_post m m' /\ (bv_unsigned clkid <> CLOCK_REALTIME -> m_real m' = m_real m).
Proof.
  intros i clkid tp eff m m' evs H.
  unfold check_clock_gettime in H.
  destruct (Z.eqb (bv_unsigned clkid) CLOCK_REALTIME) eqn:Erl; cbv iota in H.
  { split.
    - apply check_realtime_read_ok_inv in H.
      destruct H as [(_ & -> & _) | (bs & _ & _ & -> & _)];
        [apply time_post_refl | apply time_post_eq; reflexivity].
    - intro Hne. apply Z.eqb_eq in Erl. contradiction. }
  assert (Hkeep : forall m'', m'' = m -> time_post m m'' /\
            (bv_unsigned clkid <> CLOCK_REALTIME -> m_real m'' = m_real m))
    by (intros m'' ->; split; [apply time_post_refl|reflexivity]).
  destruct (clockid_percall_b clkid); cbv iota in H.
  { apply check_percall_ok_inv in H. apply Hkeep. apply H. }
  destruct (Z.eqb (bv_unsigned clkid) CLOCK_PROCESS_CPUTIME_ID); cbv iota in H.
  { apply check_percall_ok_inv in H. apply Hkeep. apply H. }
  destruct (Z.eqb (bv_unsigned clkid) CLOCK_MONOTONIC_RAW); cbv iota in H.
  { apply check_monotone_read_ok_inv in H.
    destruct H as [(_ & -> & _) | (bs & _ & Hts & -> & _)]; [apply Hkeep; reflexivity|].
    split; [|reflexivity].
    exact (time_post_with_raw_read _ _ (monotone_read_step_ok _ _ _ Hts)). }
  destruct (Z.eqb (bv_unsigned clkid) CLOCK_BOOTTIME); cbv iota in H.
  { apply check_monotone_read_ok_inv in H.
    destruct H as [(_ & -> & _) | (bs & _ & Hts & -> & _)]; [apply Hkeep; reflexivity|].
    split; [|reflexivity].
    exact (time_post_with_boot_read _ _ (monotone_read_step_ok _ _ _ Hts)). }
  destruct (negb (Z.eqb (bv_unsigned clkid) CLOCK_MONOTONIC)); cbv iota in H;
    [discriminate H|].
  apply check_monotone_read_ok_inv in H.
  destruct H as [(_ & -> & _) | (bs & _ & Hts & -> & _)]; [apply Hkeep; reflexivity|].
  split; [|reflexivity].
  exact (time_post_with_clock_read _ _ (monotone_read_step_ok _ _ _ Hts)).
Qed.

Lemma check_gettimeofday_tf : forall i tv tz eff m m' evs,
  check_gettimeofday i tv tz eff m = CheckOk m' evs -> time_post m m'.
Proof.
  intros i tv tz eff m m' evs H.
  unfold check_gettimeofday in H.
  repeat kf_step H; try apply time_post_refl; apply time_post_eq; reflexivity.
Qed.

Lemma check_nanosleep_tf : forall i rqtp rmtp eff m m' evs,
  check_nanosleep i rqtp rmtp eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i rqtp rmtp eff m m' evs H.
  unfold check_nanosleep in H.
  repeat kf_step H;
    first
    [ tf_close
    | apply clocks_after_timeout_kept
    | apply nanosleep_interrupted_kept ].
Qed.

Lemma check_pselect6_tf : forall i n32 inp outp exp tsp sig eff m m' evs,
  check_pselect6 i n32 inp outp exp tsp sig eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i n32 inp outp exp tsp sig eff m m' evs H.
  unfold check_pselect6 in H.
  destruct (pselect6_outcome i m n32 inp outp exp tsp sig) as [pa|];
    cbv beta iota in H; [|discriminate H].
  apply check_pselect_answer_model in H. subst m'.
  unfold pselect_waited. apply clocks_after_timeout_kept.
Qed.

Lemma check_ppoll_tf : forall i ufds nfds tsp sig sigsetsize eff m m' evs,
  check_ppoll i ufds nfds tsp sig sigsetsize eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i ufds nfds tsp sig sigsetsize eff m m' evs H.
  unfold check_ppoll in H.
  destruct (ppoll_outcome i m ufds nfds tsp sig sigsetsize) as [pa|];
    cbv beta iota in H; [|discriminate H].
  apply check_pselect_answer_model in H. subst m'.
  unfold ppoll_rec, pselect_waited.
  destruct (clocks_after_timeout_kept
              (pselect_wait_ns (pselect_timeout (in_mem i) tsp) pa
                 (Z.land (pa_und pa) (ppoll_rd i m ufds nfds (eff_writes eff))))
              (with_fds (ppoll_record (m_fds m) (pa_und pa)
                 (Z.land (pa_und pa) (ppoll_rd i m ufds nfds (eff_writes eff)))) m))
    as (Hp & Hr).
  split; [exact Hp | exact Hr].
Qed.

(* =========================================================================
   Every other arm, unfolded as [Checks.KillFree] unfolds it
   ========================================================================= *)



(* =========================================================================
   The arms that keep the clocks, as [Checks.KillFree] takes them apart
   ========================================================================= *)

Lemma check_rt_sigprocmask_tf : forall i how nset oset ss eff m m' evs,
  check_rt_sigprocmask i how nset oset ss eff m = CheckOk m' evs ->
  time_kept m m'.
Proof.
  intros i how nset oset ss eff m m' evs H.
  unfold check_rt_sigprocmask in H. cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_brk_tf : forall req eff m m' evs,
  check_brk req eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros req [ret ws zs us cs ci] m m' evs H.
  unfold check_brk in H.
  tf_frame H.
Qed.

Lemma check_mmap_tf : forall addr len prot flags fd off eff m m' evs,
  check_mmap addr len prot flags fd off eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros addr len prot flags fd off [ret ws zs us cs ci] m m' evs H.
  unfold check_mmap, check_mmap_fixed_overflow in H.
  cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_munmap_tf : forall addr len eff m m' evs,
  check_munmap addr len eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros addr len [ret ws zs us cs ci] m m' evs H.
  unfold check_munmap in H.
  cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_mremap_tf : forall old old_size new_size flags eff m m' evs,
  check_mremap old old_size new_size flags eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros old old_size new_size flags [ret ws zs us cs ci] m m' evs H.
  unfold check_mremap in H.
  cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_mprotect_tf : forall addr len prot eff m m' evs,
  check_mprotect addr len prot eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros addr len prot [ret ws zs us cs ci] m m' evs H.
  unfold check_mprotect in H.
  cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_madvise_tf : forall addr len advice eff m m' evs,
  check_madvise addr len advice eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros addr len advice [ret ws zs us cs ci] m m' evs H.
  unfold check_madvise in H.
  cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_read_tf : forall i fd buf count eff m m' evs,
  check_read i fd buf count eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd buf count eff m m' evs H.
  unfold check_read, check_read_urandom, check_socket_pending_error, check_access_ok_zero,
    check_eventfd_read in H.
  cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_write_tf : forall i fd buf count eff m m' evs,
  check_write i fd buf count eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd buf count eff m m' evs H.
  unfold check_write, check_write_fault_extend, check_access_ok_zero,
    check_eventfd_write, check_anon_write_fault, check_anon_fault_extend,
    anon_place_fds in H.
  cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_pread64_tf : forall i fd buf count pos eff m m' evs,
  check_pread64 i fd buf count pos eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd buf count pos eff m m' evs H.
  unfold check_pread64, check_read_urandom in H.
  cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_pwrite64_tf : forall i fd buf count pos eff m m' evs,
  check_pwrite64 i fd buf count pos eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd buf count pos eff m m' evs H.
  unfold check_pwrite64, check_write_fault_extend, check_anon_fault_extend in H.
  cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_readv_tf : forall i fd iov iovcnt eff m m' evs,
  check_readv i fd iov iovcnt eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd iov iovcnt eff m m' evs H.
  unfold check_readv in H.
  tf_frame H.
Qed.

Lemma check_writev_tf : forall i fd iov iovcnt eff m m' evs,
  check_writev i fd iov iovcnt eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd iov iovcnt eff m m' evs H.
  unfold check_writev, check_write_fault_extend, check_anon_write_fault,
    check_anon_fault_extend, anon_place_fds in H.
  cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_pwritev2_tf :
  forall i fd iov iovcnt pos_l pos_h flags eff m m' evs,
  check_pwritev2 i fd iov iovcnt pos_l pos_h flags eff m = CheckOk m' evs ->
  time_kept m m'.
Proof.
  intros i fd iov iovcnt pos_l pos_h flags eff m m' evs H.
  unfold check_pwritev2, check_anon_fault_extend in H.
  cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_openat_tf : forall i dirfd pathp flags eff m m' evs,
  check_openat i dirfd pathp flags eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i dirfd pathp flags eff m m' evs H.
  unfold check_openat, Open.check_openat_body, Open.check_openat_resolved, Open.check_openat_sep, Open.check_openat_localtime, Open.check_openat_devnull, Open.check_open_devnull, Open.check_openat_urandom, Open.check_open_urandom, Open.check_openat_procfd, Open.check_openat_tmp, Open.check_openat_read, Open.check_openat_create, Open.check_openat_excl, Open.check_openat_dir, Open.check_openat_append, Open.check_openat_rdwr, Open.check_openat_rdwr_excl, check_create_wronly, check_open_append, check_open_rdwr in H.
  tf_frame H.
Qed.

Lemma check_close_tf : forall fd eff m m' evs,
  check_close fd eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros fd eff m m' evs H.
  unfold check_close in H.
  tf_frame H.
Qed.

Lemma check_lseek_tf : forall fd off whence eff m m' evs,
  check_lseek fd off whence eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros fd off whence eff m m' evs H.
  unfold check_lseek in H.
  tf_frame H.
Qed.

Lemma check_ftruncate_tf : forall fd len eff m m' evs,
  check_ftruncate fd len eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros fd len eff m m' evs H.
  unfold check_ftruncate in H.
  tf_frame H.
Qed.

Lemma check_ioctl_tf : forall i fd req eff m m' evs,
  check_ioctl i fd req eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd req eff m m' evs H.
  unfold check_ioctl, check_siocgifindex, check_ifreq_writeback in H.
  tf_frame H.
Qed.

Lemma check_readlinkat_tf : forall dirfd eff m m' evs,
  check_readlinkat dirfd eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros dirfd eff m m' evs H.
  unfold check_readlinkat in H.
  tf_frame H.
Qed.

Lemma check_wait4_tf : forall i upid stat_addr options rusage eff m m' evs,
  check_wait4 i upid stat_addr options rusage eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i upid stat_addr options rusage eff m m' evs H.
  unfold check_wait4 in H.
  tf_frame H.
Qed.

Lemma check_fsync_tf : forall fd eff m m' evs,
  check_fsync fd eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros fd eff m m' evs H.
  unfold check_fsync in H.
  tf_frame H.
Qed.

Lemma check_getdents64_tf : forall fd count eff m m' evs,
  check_getdents64 fd count eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros fd count eff m m' evs H.
  unfold check_getdents64 in H.
  tf_frame H.
Qed.

Lemma check_flock_tf : forall fd cmd eff m m' evs,
  check_flock fd cmd eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros fd cmd eff m m' evs H.
  unfold check_flock in H.
  tf_frame H.
Qed.

Lemma check_exit_tf : forall code eff m m' evs,
  check_exit code eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros code eff m m' evs H.
  unfold check_exit in H.
  tf_frame H.
Qed.

Lemma check_set_tid_address_tf : forall eff m m' evs,
  check_set_tid_address eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros eff m m' evs H.
  unfold check_set_tid_address in H.
  tf_frame H.
Qed.

Lemma check_setsid_tf : forall eff m m' evs,
  check_setsid eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros eff m m' evs H.
  unfold check_setsid in H.
  tf_frame H.
Qed.

Lemma check_uname_tf : forall i name eff m m' evs,
  check_uname i name eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i name eff m m' evs H.
  unfold check_uname, check_uname_copy in H.
  tf_frame H.
Qed.

Lemma check_prctl_tf : forall option_ arg2 eff m m' evs,
  check_prctl option_ arg2 eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros option_ arg2 eff m m' evs H.
  unfold check_prctl in H.
  tf_frame H.
Qed.

Lemma check_prlimit64_tf : forall i pid resource new_rlim old_rlim eff m m' evs,
  check_prlimit64 i pid resource new_rlim old_rlim eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i pid resource new_rlim old_rlim eff m m' evs H.
  unfold check_prlimit64, check_rlim64_read in H.
  tf_frame H.
Qed.

Lemma check_getrandom_tf : forall i buf cap flags eff m m' evs,
  check_getrandom i buf cap flags eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i buf cap flags eff m m' evs H.
  unfold check_getrandom, check_getrandom_zero in H.
  tf_frame H.
Qed.

Lemma check_clock_getres_tf : forall i clkid tp eff m m' evs,
  check_clock_getres i clkid tp eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i clkid tp eff m m' evs H.
  unfold check_clock_getres, check_clock_getres_result in H.
  tf_frame H.
Qed.

Lemma check_dup_tf : forall oldfd eff m m' evs,
  check_dup oldfd eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros oldfd eff m m' evs H.
  unfold check_dup, check_dup_result in H.
  tf_frame H.
Qed.

Lemma check_dup3_tf : forall oldfd newfd flags eff m m' evs,
  check_dup3 oldfd newfd flags eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros oldfd newfd flags eff m m' evs H.
  unfold check_dup3 in H.
  tf_frame H.
Qed.

Lemma check_unlinkat_tf : forall i dirfd pathp flags eff m m' evs,
  check_unlinkat i dirfd pathp flags eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i dirfd pathp flags eff m m' evs H.
  unfold check_unlinkat, Namei.check_unlinkat_body, Namei.check_unlinkat_tmp, Namei.check_unlink_found, check_unlink_result,
    Namei.check_unlink_open_tmp, check_unlink_open_result, check_unlink_type_result in H.
  tf_frame H.
Qed.

Lemma check_faccessat_tf : forall i dirfd pathp mode eff m m' evs,
  check_faccessat i dirfd pathp mode eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i dirfd pathp mode eff m m' evs H.
  unfold check_faccessat, Open.check_faccessat_body, check_access_exists in H.
  tf_frame H.
Qed.

Lemma check_faccessat2_tf : forall i dirfd pathp mode flags eff m m' evs,
  check_faccessat2 i dirfd pathp mode flags eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i dirfd pathp mode flags eff m m' evs H.
  unfold check_faccessat2, Open.check_faccessat_body, check_access_exists in H.
  tf_frame H.
Qed.

Lemma check_newfstatat_tf : forall i dirfd pathp flag eff m m' evs,
  check_newfstatat i dirfd pathp flag eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i dirfd pathp flag eff m m' evs H.
  unfold check_newfstatat in H.
  tf_frame H.
Qed.

Lemma check_fstat_tf : forall i fd statbuf eff m m' evs,
  check_fstat i fd statbuf eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd statbuf eff m m' evs H.
  unfold check_fstat, check_fstat_file, check_fstat_devnull, check_fstat_urandom,
    check_fstat_chrdev, check_fstat_deliver, check_fstat_deliver_by,
    check_fstat_anon, check_fstat_anon_deliver in H.
  tf_frame H.
Qed.

Lemma check_getid_tf : forall sel eff m m' evs,
  check_getid sel eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros sel eff m m' evs H.
  unfold check_getid in H.
  tf_frame H.
Qed.

Lemma check_setid_tf : forall get put user v eff m m' evs,
  check_setid get put user v eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros get put user v eff m m' evs H.
  unfold check_setid, check_setid_result in H.
  tf_frame H.
Qed.

Lemma check_setresid_tf : forall get put user r e sv eff m m' evs,
  check_setresid get put user r e sv eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros get put user r e sv eff m m' evs H.
  unfold check_setresid, check_setid_result in H.
  tf_frame H.
Qed.

Lemma check_getgroups_tf : forall gidsetsize eff m m' evs,
  check_getgroups gidsetsize eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros gidsetsize eff m m' evs H.
  unfold check_getgroups in H.
  tf_frame H.
Qed.

Lemma check_setgroups_tf : forall eff m m' evs,
  check_setgroups eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros eff m m' evs H.
  unfold check_setgroups in H.
  tf_frame H.
Qed.

Lemma check_socket_tf : forall domain type protocol eff m m' evs,
  check_socket domain type protocol eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros domain type protocol eff m m' evs H.
  unfold check_socket, check_new_fd_result, check_errno_or_list in H.
  tf_frame H.
Qed.

Lemma check_bind_tf : forall i fd addrp addrlen eff m m' evs,
  check_bind i fd addrp addrlen eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd addrp addrlen eff m m' evs H.
  unfold check_bind, check_errno_or_success in H.
  tf_frame H.
Qed.

Lemma check_listen_tf : forall fd backlog eff m m' evs,
  check_listen fd backlog eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros fd backlog eff m m' evs H.
  unfold check_listen, check_errno_or_success, check_errno_only in H.
  tf_frame H.
Qed.

Lemma check_accept4_tf : forall fd addrp addrlenp flags eff m m' evs,
  check_accept4 fd addrp addrlenp flags eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros fd addrp addrlenp flags eff m m' evs H.
  unfold check_accept4, check_new_fd_result, check_errno_or_success, check_errno_only, check_errno_or_list in H.
  tf_frame H.
Qed.

Lemma check_fcntl_tf : forall fd cmd arg eff m m' evs,
  check_fcntl fd cmd arg eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros fd cmd arg eff m m' evs H.
  unfold check_fcntl in H.
  tf_frame H.
Qed.

Lemma check_sched_setscheduler_tf : forall i pid policy param eff m m' evs,
  check_sched_setscheduler i pid policy param eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i pid policy param eff m m' evs H.
  unfold check_sched_setscheduler in H.
  tf_frame H.
Qed.

Lemma check_sched_getaffinity_tf : forall len eff m m' evs,
  check_sched_getaffinity len eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros len eff m m' evs H.
  unfold check_sched_getaffinity in H.
  tf_frame H.
Qed.

Lemma check_sched_yield_tf : forall eff m m' evs,
  check_sched_yield eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros eff m m' evs H.
  unfold check_sched_yield in H.
  tf_frame H.
Qed.

Lemma check_sigaltstack_tf : forall i uss uoss eff m m' evs,
  check_sigaltstack i uss uoss eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i uss uoss eff m m' evs H.
  unfold check_sigaltstack in H.
  tf_frame H.
Qed.

Lemma check_rt_sigaction_tf : forall i sig act oact ss eff m m' evs,
  check_rt_sigaction i sig act oact ss eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i sig act oact ss eff m m' evs H.
  unfold check_rt_sigaction in H.
  destruct (negb (bv_eqb ss (Z_to_bv 64 8))); cbv beta iota in H;
    [tf_frame H|].
  destruct (Z.eqb (bv_unsigned sig) SIGPIPE); cbv beta iota in H.
  { exact (check_rt_sigaction_sigpipe_tf _ _ _ _ _ _ _ H). }
  tf_frame H.
Qed.

Lemma check_futex_tf : forall i uaddr op val utime eff m m' evs,
  check_futex i uaddr op val utime eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i uaddr op val utime eff m m' evs H.
  unfold check_futex, check_futex_wake_private, check_futex_wait_private in H.
  tf_frame H.
Qed.

Lemma check_set_robust_list_tf : forall len eff m m' evs,
  check_set_robust_list len eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros len eff m m' evs H.
  unfold check_set_robust_list in H.
  tf_frame H.
Qed.

Lemma check_clone_tf : forall flags eff m m' evs,
  check_clone flags eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros flags eff m m' evs H.
  unfold check_clone, check_clone_resolve, check_clone_answer in H.
  tf_frame H.
Qed.

Lemma check_clone3_tf : forall i uargs size eff m m' evs,
  check_clone3 i uargs size eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i uargs size eff m m' evs H.
  unfold check_clone3, check_clone3_resolve, check_clone_answer in H.
  tf_frame H.
Qed.

Lemma check_getsockname_tf : forall i fd eff m m' evs,
  check_getsockname i fd eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd eff m m' evs H.
  unfold check_getsockname, check_stream_getname, check_ret_writes_copyins in H. cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_getpeername_tf : forall i fd eff m m' evs,
  check_getpeername i fd eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd eff m m' evs H.
  unfold check_getpeername, check_stream_getname, check_ret_writes_copyins in H. cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_setsockopt_tf : forall i fd level optlen eff m m' evs,
  check_setsockopt i fd level optlen eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd level optlen eff m m' evs H.
  unfold check_setsockopt, check_stream_setsockopt in H. cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_getsockopt_tf : forall i fd level optlenp eff m m' evs,
  check_getsockopt i fd level optlenp eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd level optlenp eff m m' evs H.
  unfold check_getsockopt, check_stream_getsockopt, check_ret_writes_copyins in H.
  cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_shutdown_tf : forall fd how eff m m' evs,
  check_shutdown fd how eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros fd how eff m m' evs H.
  unfold check_shutdown, check_stream_shutdown in H. cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_sendto_tf : forall i fd buf count flags addrp eff m m' evs,
  check_sendto i fd buf count flags addrp eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd buf count flags addrp eff m m' evs H.
  unfold check_sendto, check_access_ok_zero, check_send_on_socket in H.
  tf_frame H.
Qed.

Lemma check_sendmsg_tf : forall i fd msgp flags eff m m' evs,
  check_sendmsg i fd msgp flags eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd msgp flags eff m m' evs H.
  unfold check_sendmsg, check_send_on_socket in H.
  tf_frame H.
Qed.

Lemma check_socketpair_tf : forall i family type protocol sv eff m m' evs,
  check_socketpair i family type protocol sv eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i family type protocol sv eff m m' evs H.
  unfold check_socketpair, check_socketpair_written, check_socketpair_faulted,
    check_socketpair_unix_written in H.
  cbv zeta in H.
  tf_frame H.
Qed.

Lemma check_recvfrom_tf : forall i fd buf size eff m m' evs,
  check_recvfrom i fd buf size eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd buf size eff m m' evs H.
  unfold check_recvfrom, check_access_ok_zero, check_recv_fd_answer in H.
  tf_frame H.
Qed.

Lemma check_recvmsg_tf : forall fd flags eff m m' evs,
  check_recvmsg fd flags eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros fd flags eff m m' evs H.
  unfold check_recvmsg, check_recv_fd_answer in H.
  tf_frame H.
Qed.

Lemma check_connect_tf : forall i fd addrp addrlen eff m m' evs,
  check_connect i fd addrp addrlen eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fd addrp addrlen eff m m' evs H.
  unfold check_connect in H.
  tf_frame H.
Qed.

Lemma check_timerfd_create_tf : forall clkid flags eff m m' evs,
  check_timerfd_create clkid flags eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros clkid flags eff m m' evs H.
  unfold check_timerfd_create in H.
  tf_frame H.
Qed.

Lemma check_eventfd2_tf : forall i flags eff m m' evs,
  check_eventfd2 i flags eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i flags eff m m' evs H.
  unfold check_eventfd2, check_new_fd_result in H.
  tf_frame H.
Qed.

Lemma check_pipe2_tf : forall i fildes flags eff m m' evs,
  check_pipe2 i fildes flags eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i fildes flags eff m m' evs H.
  unfold check_pipe2, pipe2_model in H.
  tf_frame H.
Qed.

Lemma check_getcwd_tf : forall size eff m m' evs,
  check_getcwd size eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros size eff m m' evs H.
  unfold check_getcwd in H.
  tf_frame H.
Qed.

Lemma check_epoll_create1_tf : forall flags32 eff m m' evs,
  check_epoll_create1 flags32 eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros flags32 eff m m' evs H.
  unfold check_epoll_create1 in H.
  tf_frame H.
Qed.

Lemma check_epoll_ctl_tf : forall i epfd op32 tfd event eff m m' evs,
  check_epoll_ctl i epfd op32 tfd event eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i epfd op32 tfd event eff m m' evs H.
  unfold check_epoll_ctl in H.
  tf_frame H.
Qed.

Lemma check_epoll_pwait_tf : forall i epfd events maxevents32 sigmask sigsetsize eff m m' evs,
  check_epoll_pwait i epfd events maxevents32 sigmask sigsetsize eff m = CheckOk m' evs -> time_kept m m'.
Proof.
  intros i epfd events maxevents32 sigmask sigsetsize eff m m' evs H.
  unfold check_epoll_pwait in H.
  tf_frame H.
Qed.

Lemma check_getpid_tf : forall eff m m' evs,
  check_getpid eff m = CheckOk m' evs -> time_kept m m'.
Proof. exact check_set_tid_address_tf. Qed.

Lemma check_gettid_tf : forall eff m m' evs,
  check_gettid eff m = CheckOk m' evs -> time_kept m m'.
Proof. exact check_set_tid_address_tf. Qed.

(* =========================================================================
   The table, the dispatcher, the spec
   ========================================================================= *)

(** What one dispatcher arm owes: the two arms that read a clock are named
    by their numbers and handled through [Checks.Sys.DispatchCompute];
    every other arm keeps the clocks and the wall reading. *)
Definition arm_time (c : CheckedArm) : Prop :=
  ca_no c = 113%Z \/ ca_no c = 169%Z
  \/ (forall i eff m m' evs, ca_check c i eff m = CheckOk m' evs -> time_kept m m').

Lemma checked_table_time : Forall arm_time checked_table.
Proof.
  unfold checked_table.
  repeat apply Forall_cons.
  all: try exact (Forall_nil arm_time).
  all: unfold arm_time.
  all: first [ (left; reflexivity) | (right; left; reflexivity) | (right; right) ].
  all: intros i eff m m' evs H; autorewrite with arm_unfold in H.
  all: first
    [ fail
    | eapply check_brk_tf; eassumption
    | eapply check_mmap_tf; eassumption
    | eapply check_munmap_tf; eassumption
    | eapply check_mremap_tf; eassumption
    | eapply check_mprotect_tf; eassumption
    | eapply check_madvise_tf; eassumption
    | eapply check_read_tf; eassumption
    | eapply check_write_tf; eassumption
    | eapply check_pread64_tf; eassumption
    | eapply check_pwrite64_tf; eassumption
    | eapply check_readv_tf; eassumption
    | eapply check_writev_tf; eassumption
    | eapply check_pwritev2_tf; eassumption
    | eapply check_openat_tf; eassumption
    | eapply check_close_tf; eassumption
    | eapply check_lseek_tf; eassumption
    | eapply check_ftruncate_tf; eassumption
    | eapply check_ioctl_tf; eassumption
    | eapply check_readlinkat_tf; eassumption
    | eapply check_wait4_tf; eassumption
    | eapply check_fsync_tf; eassumption
    | eapply check_getdents64_tf; eassumption
    | eapply check_flock_tf; eassumption
    | eapply check_exit_tf; eassumption
    | eapply check_set_tid_address_tf; eassumption
    | eapply check_getpid_tf; eassumption
    | eapply check_gettid_tf; eassumption
    | eapply check_setsid_tf; eassumption
    | eapply check_uname_tf; eassumption
    | eapply check_prctl_tf; eassumption
    | eapply check_prlimit64_tf; eassumption
    | eapply check_getrandom_tf; eassumption
    | eapply check_clock_getres_tf; eassumption
    | eapply check_nanosleep_tf; eassumption
    | eapply check_dup_tf; eassumption
    | eapply check_dup3_tf; eassumption
    | eapply check_unlinkat_tf; eassumption
    | eapply check_faccessat_tf; eassumption
    | eapply check_faccessat2_tf; eassumption
    | eapply check_pselect6_tf; eassumption
    | eapply check_ppoll_tf; eassumption
    | eapply check_newfstatat_tf; eassumption
    | eapply check_fstat_tf; eassumption
    | eapply check_getid_tf; eassumption
    | eapply check_setid_tf; eassumption
    | eapply check_setresid_tf; eassumption
    | eapply check_getgroups_tf; eassumption
    | eapply check_setgroups_tf; eassumption
    | eapply check_socket_tf; eassumption
    | eapply check_bind_tf; eassumption
    | eapply check_listen_tf; eassumption
    | eapply check_accept4_tf; eassumption
    | eapply check_fcntl_tf; eassumption
    | eapply check_sched_setscheduler_tf; eassumption
    | eapply check_sched_getaffinity_tf; eassumption
    | eapply check_sched_yield_tf; eassumption
    | eapply check_sigaltstack_tf; eassumption
    | eapply check_rt_sigaction_tf; eassumption
    | eapply check_tkill_tf; eassumption
    | eapply check_tgkill_tf; eassumption
    | eapply check_rt_sigprocmask_tf; eassumption
    | eapply check_futex_tf; eassumption
    | eapply check_set_robust_list_tf; eassumption
    | eapply check_clone_tf; eassumption
    | eapply check_clone3_tf; eassumption
    | eapply check_getsockname_tf; eassumption
    | eapply check_getpeername_tf; eassumption
    | eapply check_setsockopt_tf; eassumption
    | eapply check_getsockopt_tf; eassumption
    | eapply check_shutdown_tf; eassumption
    | eapply check_sendto_tf; eassumption
    | eapply check_sendmsg_tf; eassumption
    | eapply check_socketpair_tf; eassumption
    | eapply check_recvfrom_tf; eassumption
    | eapply check_recvmsg_tf; eassumption
    | eapply check_connect_tf; eassumption
    | eapply check_timerfd_create_tf; eassumption
    | eapply check_eventfd2_tf; eassumption
    | eapply check_pipe2_tf; eassumption
    | eapply check_getcwd_tf; eassumption
    | eapply check_epoll_create1_tf; eassumption
    | eapply check_epoll_ctl_tf; eassumption
    | eapply check_epoll_pwait_tf; eassumption
    | fail 1 "checked_table_time has no case for this dispatcher arm: give the new checker a *_tf lemma and add it to the list above" ].
Qed.

Lemma lookup_ca_no : forall t n c, lookup_ca t n = Some c -> ca_no c = n.
Proof.
  induction t as [|a t IH]; intros n c H; cbn [lookup_ca] in H; [discriminate|].
  destruct (Z.eqb (ca_no a) n) eqn:E.
  - injection H as <-. apply Z.eqb_eq. exact E.
  - exact (IH n c H).
Qed.

(** EVERY ACCEPTED OUTCOME keeps the monotone clocks from falling, and
    keeps the wall reading unless the call read the wall clock. *)
Theorem check_syscall_time_frame : forall i eff m m' evs,
  check_syscall i eff m = CheckOk m' evs ->
  time_post m m' /\ (realtime_input i = false -> m_real m' = m_real m).
Proof.
  intros i eff m m' evs H.
  destruct (Z.eq_dec (bv_unsigned (in_sysno i)) 113%Z) as [E|N1].
  { rewrite (check_syscall_clock_gettime _ _ _ E) in H.
    destruct (check_clock_gettime_tf _ _ _ _ _ _ _ H) as [Hp Hr].
    split; [exact Hp|]. intros Hrt. apply Hr. intros Hz.
    unfold realtime_input in Hrt. rewrite E, Hz in Hrt.
    vm_compute in Hrt. discriminate Hrt. }
  destruct (Z.eq_dec (bv_unsigned (in_sysno i)) 169%Z) as [E|N2].
  { rewrite (check_syscall_gettimeofday _ _ _ E) in H.
    split; [exact (check_gettimeofday_tf _ _ _ _ _ _ _ H)|].
    intros Hrt. unfold realtime_input in Hrt. rewrite E, orb_true_r in Hrt.
    discriminate Hrt. }
  unfold check_syscall in H.
  destruct (lookup_ca checked_table (bv_unsigned (in_sysno i))) as [c|] eqn:Elk;
    [|discriminate H].
  pose proof checked_table_time as Hall. rewrite Forall_forall in Hall.
  pose proof (lookup_ca_no _ _ _ Elk) as Hno.
  destruct (Hall c (lookup_ca_In _ _ _ Elk)) as [Hc | [Hc | Hc]].
  - exfalso. apply N1. rewrite <- Hno. exact Hc.
  - exfalso. apply N2. rewrite <- Hno. exact Hc.
  - destruct (Hc i eff m m' evs H) as [Hp Hr]. split; [exact Hp | intros _; exact Hr].
Qed.

Theorem syscall_spec_time_frame : forall i m eff m' evs,
  syscall_spec i m (Ok eff m' evs) ->
  time_post m m' /\ (realtime_input i = false -> m_real m' = m_real m).
Proof.
  intros i m eff m' evs H. apply check_syscall_ok_iff in H.
  exact (check_syscall_time_frame _ _ _ _ _ H).
Qed.
