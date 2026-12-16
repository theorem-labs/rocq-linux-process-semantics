(** * LinuxProcessSem.Checks.NetlinkLaws — the laws of the interface set,
      proved

    Not part of the trusted specification: theorems ABOUT it.  The
    launch environment's interfaces ([State.in_ifaces], copied into
    [State.m_ifaces] and never written) answer three calls, and each law
    below says how.  Each is stated for any specification of its call
    ([nl_dump_law_of] and its siblings) and proved of the model's; each
    control is that specification with one rule changed, and the law is
    false of it.

    - THE DUMP LAW ([nl_dump_law]): an RTM_GETLINK or RTM_GETADDR dump
      of a set whose indices are distinct reports every interface once,
      in increasing index order ([for_each_netdev_dump] walks
      [dev_by_index]), the IPv4 addresses before the IPv6 ones, and ends
      in NLMSG_DONE.  [nl_send_queues_dump] says a send that succeeds
      queues exactly that dump of [m_ifaces].  Control:
      [ctl_dump_law_fails], the dump in the order the set lists.
    - THE SIOCGIFINDEX LAW ([siocgifindex_law]): with the 40 bytes
      readable and writable, a name the set holds answers 0 and writes
      that device's index, and a name it does not hold answers -ENODEV
      and writes nothing; nothing else, and never a decline.  Control:
      [ctl_siocgif_law_fails], the rule before the interface set was an
      input (c0dd863a's [siocgifindex_spec], which declined every name
      but "lo").
    - THE SOCKET LAW ([netlink_socket_law]): [socket(AF_NETLINK,
      SOCK_RAW or SOCK_DGRAM, NETLINK_ROUTE)], with or without
      SOCK_CLOEXEC, always has an outcome, and every outcome is an
      answer, never -EAFNOSUPPORT.  Control: [ctl_socket_law_fails], the
      family answered -EAFNOSUPPORT.

    THE LAUNCH CONDITION.  Every named launch of [Run] asks that the
    device "lo" names be at index 1 ([Run.lo_index_1_b]); under it the
    SIOCGIFINDEX answer for "lo" is the one c0dd863a gave from its
    loopback assumption ([siocgifindex_lo_unchanged],
    [valid_input_siocgifindex_lo_unchanged]).  Control:
    [ctl_lo_launch_refused], a set without "lo" at 1 is refused.

    THE NAMES.  [State.dev_valid_name_b] is net/core/dev.c's
    [dev_valid_name]; "127.0.0.1" is a valid name, a device of that name
    is admitted by the launch condition and found by SIOCGIFINDEX
    ([dev_valid_name_127_0_0_1], [siocgifindex_finds_127_0_0_1]), and a
    name holding "/" is not valid ([ctl_dev_valid_name_slash]). *)

From Stdlib Require Import ZArith List Bool Lia Permutation Sorted.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Witness Require Import Net.Socket.
Import ListNotations.
Open Scope bv_scope.

(* ===================================================================== *)
(** ** The dump law *)

(** The messages of a dump that reports the interfaces [L] in the order
    [L] lists them: [Rtnetlink.nl_dump]'s body with [L] for the sorted
    set. *)
Definition dump_of (req : NlReq) (seq : Z) (L : list Iface) : list nlpat :=
  match req with
  | NrLink => map (link_msg seq) L
  | NrAddr fam =>
      (if Z.eqb fam AF_INET6 then []
       else flat_map (fun i => map (addr4_msg seq (if_index i)) (if_addrs4 i)) L)
      ++ (if Z.eqb fam AF_INET then []
          else flat_map (fun i => map (addr6_msg seq (if_index i)) (if_addrs6 i)) L)
  end ++ [done_msg seq].

Definition index_lt (a b : Iface) : Prop := (if_index a < if_index b)%Z.

Definition nl_dump_law_of (D : NlReq -> Z -> list Iface -> list nlpat) : Prop :=
  forall req seq ifs, List.NoDup (map if_index ifs) ->
    exists L, Permutation ifs L /\ Sorted index_lt L /\ D req seq ifs = dump_of req seq L.

Lemma iface_insert_perm : forall i l, Permutation (iface_insert i l) (i :: l).
Proof.
  intros i l. induction l as [|j r IH]; cbn [iface_insert]; [reflexivity|].
  destruct (if_index i <=? if_index j)%Z; [reflexivity|].
  eapply perm_trans; [apply perm_skip, IH|]. apply perm_swap.
Qed.

Lemma ifaces_by_index_perm : forall ifs, Permutation ifs (ifaces_by_index ifs).
Proof.
  induction ifs as [|i r IH]; [reflexivity|].
  cbn [ifaces_by_index fold_right]. fold (ifaces_by_index r).
  eapply perm_trans; [apply perm_skip, IH|].
  apply Permutation_sym, iface_insert_perm.
Qed.

Lemma iface_insert_hdrel : forall j i l,
  index_lt j i -> HdRel index_lt j l -> HdRel index_lt j (iface_insert i l).
Proof.
  intros j i l Hji Hl. destruct l as [|k r]; cbn [iface_insert].
  - constructor. exact Hji.
  - destruct (if_index i <=? if_index k)%Z.
    + constructor. exact Hji.
    + constructor. apply HdRel_inv in Hl. exact Hl.
Qed.

Lemma iface_insert_sorted : forall i l,
  Sorted index_lt l -> ~ In (if_index i) (map if_index l) ->
  Sorted index_lt (iface_insert i l).
Proof.
  intros i l. induction l as [|j r IH]; intros Hs Hn; cbn [iface_insert].
  - repeat constructor.
  - apply Sorted_inv in Hs as [Hr Hj].
    cbn [map In] in Hn.
    destruct (if_index i <=? if_index j)%Z eqn:E.
    + apply Z.leb_le in E. constructor; [constructor; assumption|].
      constructor. unfold index_lt. intuition lia.
    + apply Z.leb_gt in E. constructor.
      * apply IH; [exact Hr | intuition].
      * apply iface_insert_hdrel; [unfold index_lt; lia | exact Hj].
Qed.

Lemma ifaces_by_index_sorted : forall ifs,
  List.NoDup (map if_index ifs) -> Sorted index_lt (ifaces_by_index ifs).
Proof.
  induction ifs as [|i r IH]; intros Hnd; cbn [ifaces_by_index fold_right].
  - constructor.
  - fold (ifaces_by_index r). cbn [map] in Hnd. apply List.NoDup_cons_iff in Hnd as [Hn Hnd].
    apply iface_insert_sorted; [exact (IH Hnd)|].
    intro Hin. apply Hn.
    eapply Permutation_in; [|exact Hin].
    apply Permutation_map, Permutation_sym, ifaces_by_index_perm.
Qed.

Theorem nl_dump_law : nl_dump_law_of nl_dump.
Proof.
  intros req seq ifs Hnd. exists (ifaces_by_index ifs).
  split; [apply ifaces_by_index_perm|].
  split; [exact (ifaces_by_index_sorted ifs Hnd)|].
  destruct req; reflexivity.
Qed.

(** THE CONTROL: the dump in the order the set lists the interfaces, not
    in index order. *)
Definition nl_dump_unsorted (req : NlReq) (seq : Z) (ifs : list Iface) : list nlpat :=
  dump_of req seq ifs.

Definition ctl_if2 : Iface :=
  mkIface [Z_to_bv 8 98] [] 2%Z 1%Z 0%Z [] [] [] [].

Lemma ctl_dump_law_fails : ~ nl_dump_law_of nl_dump_unsorted.
Proof.
  intros H.
  destruct (H NrLink 0%Z [ctl_if2; lo_iface]) as (L & Hp & Hs & He).
  { cbn [map]. apply List.NoDup_cons.
    - cbn. intros [Hc|[]]. discriminate Hc.
    - apply List.NoDup_cons; [intros []|constructor]. }
  apply Permutation_length_2_inv in Hp as [-> | ->].
  - apply Sorted_inv in Hs as [_ Hh]. apply HdRel_inv in Hh.
    unfold index_lt in Hh. cbn in Hh. lia.
  - apply (f_equal (fun l => map (option_map bv_unsigned) (hd [] l))) in He.
    vm_compute in He. discriminate He.
Qed.

(** A send that succeeds, of a request [Netlink.nl_request] parses,
    leaves the socket holding exactly [nl_dump] of the model's interface
    set, behind the error message the kernel would hold had the first
    buffer failed. *)
Theorem nl_send_queues_dump : forall fd st buf count i m eff m' evs bs req seq,
  copy_bytes_map (in_mem i) buf (bv_unsigned count) = Some bs ->
  nl_request bs = Some (req, seq) ->
  nl_send fd st buf count i m i m (Ok eff m' evs) ->
  eff_ret eff = count ->
  m' = nl_model fd (mkNlSock true (nl_dump req seq (m_ifaces m)) true
                     (Some (nl_enobufs_ack seq bs)) (nl_maxrecv st)) m.
Proof.
  intros fd st buf count i m eff m' evs bs req seq Hc Hr Hs Hret.
  apply check_nl_send_complete_ok in Hs. unfold check_nl_send in Hs.
  destruct (negb (nl_idle_b st)); [discriminate|].
  destruct (w_is0 count) eqn:Hz.
  { apply check_ret_only_ok_iff in Hs as (-> & _ & _).
    cbn [eff_ret] in Hret. subst count. vm_compute in Hz. discriminate Hz. }
  destruct (NL_SEND_MAX <? bv_unsigned count)%Z eqn:Hmax; [discriminate|].
  apply Z.ltb_ge in Hmax. unfold NL_SEND_MAX in Hmax.
  rewrite Hc, Hr in Hs.
  destruct (check_nl_early fd st eff m) as [m1 evs1| |] eqn:He.
  - exfalso.
    apply (check_nl_early_ok_iff fd st eff m m1 evs1 i) in He.
    apply nl_send_early_ok_iff in He.
    destruct He as [(-> & _ & _) | (_ & (e & Hin & ->) & _ & _)];
      cbn [eff_ret] in Hret; subst count.
    + rewrite errno_ret_unsigned in Hmax by (unfold ENOBUFS; lia).
      unfold two_pow_64, ENOBUFS in Hmax. lia.
    + cbn in Hin. unfold ENOMEM, EOVERFLOW, E2BIG in Hin.
      destruct Hin as [<-|[<-|[<-|[]]]];
        rewrite errno_ret_unsigned in Hmax by lia; unfold two_pow_64 in Hmax; lia.
  - apply check_ret_only_copyins_ok_iff in Hs as (_ & -> & _). reflexivity.
  - apply check_ret_only_copyins_ok_iff in Hs as (_ & -> & _). reflexivity.
Qed.

(* ===================================================================== *)
(** ** The SIOCGIFINDEX law *)

Definition ifr_ok_eff (argp : word) (ifr : list byte) (idx : Z) : SyscallEffect :=
  with_copyins [(argp, Z.to_nat IFREQ_SIZE)]
    (mkEffect (Z_to_bv 64 0) [(argp, ifreq_with_index ifr idx)] []).

Definition ifr_enodev_eff (argp : word) : SyscallEffect :=
  with_copyins [(argp, Z.to_nat IFREQ_SIZE)] (mkEffect (errno_ret ENODEV) [] []).

Definition siocgif_law_of (S : word -> list Iface -> SyscallInput -> Sys SyscallEffect)
    : Prop :=
  forall argp ifs i m ifr w,
    copy_bytes_map (in_mem i) argp IFREQ_SIZE = Some ifr ->
    read_bytes_map (in_wmem i) argp (Z_to_bv 64 IFREQ_SIZE) = Some w ->
    (forall dev, ifaces_find_name ifs (ifreq_name ifr) = Some dev ->
       forall o, S argp ifs i i m o <-> o = Ok (ifr_ok_eff argp ifr (if_index dev)) m [])
    /\ (ifaces_find_name ifs (ifreq_name ifr) = None ->
       forall o, S argp ifs i i m o <-> o = Ok (ifr_enodev_eff argp) m []).

(** [record_copyins] over one answer: that answer with the ledger, and
    nothing else. *)
Local Lemma record_pure_iff : forall reads (e : SyscallEffect) i m o,
  eff_copyins e = [] ->
  record_copyins reads (pure e) i m o <-> o = Ok (with_copyins reads e) m [].
Proof.
  intros reads e i m o He. unfold record_copyins, bind, pure. split.
  - destruct o as [e' m' evs|].
    + intros (x & m1 & evs1 & evs2 & H1 & H2 & H3).
      cbv beta in H1, H2. inversion H1; subst. inversion H2; subst.
      rewrite He, app_nil_r. reflexivity.
    + intros [H1 | (x & m1 & evs1 & H1 & H2)]; cbv beta in *; discriminate.
  - intros ->. exists e, m, [], []. split; [reflexivity|].
    split; [rewrite He, app_nil_r; reflexivity | reflexivity].
Qed.

Theorem siocgifindex_law : siocgif_law_of siocgifindex_spec.
Proof.
  intros argp ifs i m ifr w Hc Hw. unfold siocgifindex_spec. rewrite Hc.
  split.
  - intros dev Hf o. rewrite Hf, Hw. cbv beta iota. unfold ifr_ok_eff.
    apply record_pure_iff. reflexivity.
  - intros Hf o. rewrite Hf. cbv beta iota. unfold ifr_enodev_eff, err_ret, ret_only.
    apply record_pure_iff. reflexivity.
Qed.

(** THE RULE BEFORE THE INTERFACE SET WAS AN INPUT, as c0dd863a wrote
    it (theories/LinuxProcessSem/Sys/Fs/Ioctl.v): "lo" answered from the
    assumption that the loopback is named "lo", every other name
    declined. *)
Definition ifreq_names_lo_c0dd863a (ifr : list byte) : bool :=
  match ifr with
  | b0 :: b1 :: b2 :: _ =>
      (Z.eqb (bv_unsigned b0) 108 && Z.eqb (bv_unsigned b1) 111
       && (Z.eqb (bv_unsigned b2) 0 || Z.eqb (bv_unsigned b2) 58))%bool
  | _ => false
  end.

Definition siocgifindex_c0dd863a (argp : word) (i : SyscallInput) : Sys SyscallEffect :=
  match copy_bytes_map (in_mem i) argp IFREQ_SIZE with
  | None => err_ret EFAULT
  | Some ifr =>
      record_copyins [(argp, Z.to_nat IFREQ_SIZE)]
        (if negb (ifreq_names_lo_c0dd863a ifr) then unmodeled
         else
         match read_bytes_map (in_wmem i) argp (Z_to_bv 64 IFREQ_SIZE) with
         | Some _ =>
             pure (mkEffect (Z_to_bv 64 0)
                     [(argp, ifreq_with_index ifr LOOPBACK_IFINDEX)] [])
         | None =>
             match read_bytes_map (in_wmem i) argp (Z_to_bv 64 1) with
             | None => err_ret EFAULT
             | Some _ => unmodeled
             end
         end)
  end.

(** A fixed input and model for the controls: memory that reads 'e'
    everywhere and takes every byte. *)
Definition nl_ctl_input : SyscallInput :=
  mkInput (Z_to_bv 64 29) [Z_to_bv 64 3; SIOCGIFINDEX; Z_to_bv 64 4096; Z_to_bv 64 0;
                           Z_to_bv 64 0; Z_to_bv 64 0]
    (fun _ => Some (Z_to_bv 8 101)) (fun _ => Some (Z_to_bv 8 0)).

Definition nl_ctl_proc_input : ProcInput :=
  mkProcInput [[]] [] [] IEof (Z_to_bv 64 1000) (Z_to_bv 64 1000) [] net_silent
    default_nofile (Z_to_bv 64 0) (Z_to_bv 64 0) false Sv48.

Definition nl_ctl_model : Model :=
  init_model [] (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) 0%Z nl_ctl_proc_input.

Lemma ctl_siocgif_law_fails :
  ~ siocgif_law_of (fun argp (_ : list Iface) i => siocgifindex_c0dd863a argp i).
Proof.
  intros H.
  assert (Hc : copy_bytes_map (in_mem nl_ctl_input) (Z_to_bv 64 4096) IFREQ_SIZE
               = Some (repeat (Z_to_bv 8 101) 40)) by reflexivity.
  assert (Hw : read_bytes_map (in_wmem nl_ctl_input) (Z_to_bv 64 4096) (Z_to_bv 64 IFREQ_SIZE)
               = Some (repeat (Z_to_bv 8 0) 40)) by reflexivity.
  destruct (H (Z_to_bv 64 4096) [] nl_ctl_input nl_ctl_model _ _ Hc Hw) as [_ Hnone].
  specialize (Hnone eq_refl (Ok (ifr_enodev_eff (Z_to_bv 64 4096)) nl_ctl_model [])).
  pose proof (proj2 Hnone eq_refl) as Hs. cbv beta in Hs.
  unfold siocgifindex_c0dd863a in Hs. rewrite Hc in Hs.
  unfold record_copyins, bind in Hs.
  destruct Hs as (x & m1 & evs1 & evs2 & H1 & _).
  vm_compute in H1. discriminate H1.
Qed.

(* ===================================================================== *)
(** ** The launch condition, and "lo" unchanged *)

(** The name [dev_ioctl] looks up, for the 40 bytes c0dd863a read as
    "lo": "lo". *)
Lemma ifreq_name_of_lo : forall ifr,
  ifreq_names_lo_c0dd863a ifr = true ->
  ifreq_name ifr = [Z_to_bv 8 108; Z_to_bv 8 111].
Proof.
  intros [|b0 [|b1 [|b2 r]]] H; try discriminate H.
  cbn [ifreq_names_lo_c0dd863a] in H.
  apply andb_true_iff in H as [H H2]. apply andb_true_iff in H as [H0 H1].
  apply Z.eqb_eq in H0, H1.
  assert (E0 : b0 = Z_to_bv 8 108) by (apply bv_eq; rewrite H0; reflexivity).
  assert (E1 : b1 = Z_to_bv 8 111) by (apply bv_eq; rewrite H1; reflexivity).
  subst b0 b1. unfold ifreq_name.
  apply orb_true_iff in H2 as [H2 | H2]; apply Z.eqb_eq in H2.
  all: cbn [firstn bytes_before];
    do 3 (rewrite ?H0, ?H1, ?H2; cbn [Z.eqb Pos.eqb bytes_before]);
    reflexivity.
Qed.

(** UNDER THE LAUNCH CONDITION, THE ANSWER FOR "lo" IS c0dd863a's:
    whenever the 40 bytes read as "lo", SIOCGIFINDEX on the interface
    set is the same specification as the rule before the set was an
    input. *)
Theorem siocgifindex_lo_unchanged : forall argp ifs i,
  lo_index_1_b ifs = true ->
  (forall ifr, copy_bytes_map (in_mem i) argp IFREQ_SIZE = Some ifr ->
               ifreq_names_lo_c0dd863a ifr = true) ->
  siocgifindex_spec argp ifs i = siocgifindex_c0dd863a argp i.
Proof.
  intros argp ifs i Hlo Hname.
  unfold siocgifindex_spec, siocgifindex_c0dd863a.
  destruct (copy_bytes_map (in_mem i) argp IFREQ_SIZE) as [ifr|] eqn:Hc; [|reflexivity].
  pose proof (Hname ifr Hc) as Hn.
  rewrite (ifreq_name_of_lo ifr Hn), Hn. cbn [negb].
  unfold lo_index_1_b in Hlo.
  destruct (ifaces_find_name ifs [Z_to_bv 8 108; Z_to_bv 8 111]) as [dev|];
    cbv beta iota in Hlo; [|discriminate Hlo].
  apply Z.eqb_eq in Hlo. cbv beta iota. rewrite Hlo. reflexivity.
Qed.

(** ... on every input a named launch admits, from the model the run
    starts in. *)
Theorem valid_input_siocgifindex_lo_unchanged :
  forall inp reserved brk0 mbase sp lim argp i,
  valid_input inp ->
  (forall ifr, copy_bytes_map (in_mem i) argp IFREQ_SIZE = Some ifr ->
               ifreq_names_lo_c0dd863a ifr = true) ->
  siocgifindex_spec argp (m_ifaces (init_model reserved brk0 mbase sp lim inp)) i
  = siocgifindex_c0dd863a argp i.
Proof.
  intros inp reserved brk0 mbase sp lim argp i Hv Hname.
  apply siocgifindex_lo_unchanged; [|exact Hname].
  exact (valid_input_lo_index_1 inp Hv).
Qed.

Lemma lo_index_1_default : lo_index_1_b default_ifaces = true.
Proof. reflexivity. Qed.

(** THE CONTROL: an interface set in which "lo" is not at index 1 is
    refused by [Run.valid_input] and by [Run.valid_input_abort]; the
    empty set and a loopback at index 2 are two such sets. *)
Definition lo_at_2 : Iface :=
  mkIface (if_name lo_iface) [] 2%Z (if_type lo_iface) (if_flags lo_iface)
    (if_hwaddr lo_iface) (if_brdaddr lo_iface) (if_addrs4 lo_iface) (if_addrs6 lo_iface).

Lemma ctl_lo_launch_refused :
  (forall inp, lo_index_1_b (in_ifaces inp) = false -> ~ valid_input inp)
  /\ (forall inp, lo_index_1_b (in_ifaces inp) = false -> ~ valid_input_abort inp)
  /\ lo_index_1_b [] = false
  /\ lo_index_1_b [lo_at_2] = false.
Proof.
  split; [|split; [|split]].
  - intros inp Hf Hv. rewrite (valid_input_lo_index_1 inp Hv) in Hf. discriminate Hf.
  - intros inp Hf Hv. rewrite (valid_input_abort_lo_index_1 inp Hv) in Hf.
    discriminate Hf.
  - reflexivity.
  - vm_compute. reflexivity.
Qed.

(* ===================================================================== *)
(** ** The names *)

Definition name_127_0_0_1 : list byte :=
  map (Z_to_bv 8) [49; 50; 55; 46; 48; 46; 48; 46; 49]%Z.

Lemma dev_valid_name_127_0_0_1 : dev_valid_name_b name_127_0_0_1 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ctl_dev_valid_name_slash :
  dev_valid_name_b (map (Z_to_bv 8) [97; 47; 98]%Z) = false.
Proof. vm_compute. reflexivity. Qed.

Definition if_127_0_0_1 : Iface := mkIface name_127_0_0_1 [] 2%Z 1%Z 0%Z [] [] [] [].

(** A device named "127.0.0.1" beside the loopback: the launch condition
    admits the set, and SIOCGIFINDEX of that name finds index 2. *)
Lemma siocgifindex_finds_127_0_0_1 :
  lo_index_1_b [lo_iface; if_127_0_0_1] = true
  /\ option_map if_index (ifaces_find_name [lo_iface; if_127_0_0_1]
                            (ifreq_name (name_127_0_0_1 ++ repeat (Z_to_bv 8 0) 31)))
     = Some 2%Z.
Proof. split; vm_compute; reflexivity. Qed.

(* ===================================================================== *)
(** ** The socket law *)

Definition nl_socket_law_of (S : word -> word -> word -> Sys SyscallEffect) : Prop :=
  forall ty cl i m,
    ty = SOCK_RAW \/ ty = SOCK_DGRAM -> cl = 0%Z \/ cl = SOCK_CLOEXEC ->
    (exists o, S (Z_to_bv 64 AF_NETLINK) (Z_to_bv 64 (ty + cl)) (Z_to_bv 64 NETLINK_ROUTE)
                 i m o)
    /\ (forall o, S (Z_to_bv 64 AF_NETLINK) (Z_to_bv 64 (ty + cl)) (Z_to_bv 64 NETLINK_ROUTE)
                    i m o ->
          exists eff m' evs, o = Ok eff m' evs /\ eff_ret eff <> errno_ret EAFNOSUPPORT).

Local Lemma check_socket_netlink : forall ty cl eff m,
  ty = SOCK_RAW \/ ty = SOCK_DGRAM -> cl = 0%Z \/ cl = SOCK_CLOEXEC ->
  check_socket (Z_to_bv 64 AF_NETLINK) (Z_to_bv 64 (ty + cl)) (Z_to_bv 64 NETLINK_ROUTE) eff m
  = check_new_fd_result socket_netlink_errnos eff m
      (fun fd => with_fds (fd_insert (m_fds m) fd (FdNetlink nl_fresh)) m).
Proof.
  intros ty cl eff m Hty Hcl.
  destruct Hty as [-> | ->]; destruct Hcl as [-> | ->]; reflexivity.
Qed.

Theorem netlink_socket_law : nl_socket_law_of socket_spec.
Proof.
  intros ty cl i m Hty Hcl. split.
  - eexists. apply socket_witness_ok.
  - intros [eff m' evs|] Ho.
    + apply check_socket_complete_ok in Ho.
      rewrite (check_socket_netlink ty cl eff m Hty Hcl) in Ho.
      exists eff, m', evs. split; [reflexivity|].
      unfold check_new_fd_result in Ho.
      destruct eff as [ret ws zs us cs cis]; cbn [eff_ret].
      destruct ws; [|discriminate]; destruct zs; [|discriminate];
        destruct us; [|discriminate]; destruct cs; [|discriminate];
        destruct cis; [|discriminate].
      intros ->.
      destruct (errno_ret_in socket_netlink_errnos (errno_ret EAFNOSUPPORT)) eqn:Hin.
      * vm_compute in Hin. discriminate Hin.
      * destruct (fd_lookup (m_fds m) (errno_ret EAFNOSUPPORT)); [discriminate|].
        destruct (bv_eqb (errno_ret EAFNOSUPPORT) (alloc_fd (m_fds m))) eqn:Ha;
          [|discriminate].
        apply bv_eqb_eq in Ha.
        pose proof (errno_ret_in_alloc_fd [EAFNOSUPPORT] (m_fds m) eq_refl) as Hf.
        rewrite <- Ha, (errno_ret_in_intro [EAFNOSUPPORT] EAFNOSUPPORT (or_introl eq_refl))
          in Hf.
        discriminate Hf.
    + exfalso.
      apply (check_socket_complete_unmodeled _ _ _ m i (mkEffect (Z_to_bv 64 0) [] []))
        in Ho.
      rewrite (check_socket_netlink ty cl _ m Hty Hcl) in Ho.
      exact (check_new_fd_result_no_unmodeled _ _ _ _ Ho).
Qed.

(** THE CONTROL: the family answered -EAFNOSUPPORT, as a kernel built
    without it would. *)
Definition ctl_socket_eafnosupport (domain type protocol : word) : Sys SyscallEffect :=
  if socket_netlink_b (sint32 domain) (Z.land (bv_unsigned (abi_low32 type)) SOCK_TYPE_MASK)
       (sint32 protocol)
  then err_ret EAFNOSUPPORT
  else socket_spec domain type protocol.

Lemma ctl_socket_law_fails : ~ nl_socket_law_of ctl_socket_eafnosupport.
Proof.
  intros H.
  destruct (H SOCK_RAW 0%Z nl_ctl_input nl_ctl_model (or_introl eq_refl) (or_introl eq_refl))
    as [_ Hall].
  assert (Hp : ctl_socket_eafnosupport (Z_to_bv 64 AF_NETLINK) (Z_to_bv 64 (SOCK_RAW + 0))
                 (Z_to_bv 64 NETLINK_ROUTE) nl_ctl_input nl_ctl_model
                 (Ok (mkEffect (errno_ret EAFNOSUPPORT) [] []) nl_ctl_model [])).
  { unfold ctl_socket_eafnosupport.
    match goal with |- context [if ?b then _ else _] =>
      replace b with true by (vm_compute; reflexivity) end.
    cbv beta iota. unfold err_ret, ret_only, pure. reflexivity. }
  destruct (Hall _ Hp) as (eff & m' & evs & Heq & Hne).
  injection Heq as <- _ _. apply Hne. reflexivity.
Qed.
