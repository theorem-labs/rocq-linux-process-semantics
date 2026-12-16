(* The Print Assumptions record of the clock laws, their controls,
   epoll_pwait_never_zero, and the interface-set laws and their controls.
   It is a file of its own because Checker.v is
   stamped from the pinned template of tools/gen_checker.py, which names
   only an example's two theorems; .github/laws_check.py compiles this
   file against the built tree and applies check_assumptions.py's
   allow-list to each block, read in the form Checker.v prints. *)
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ClockLaws NetlinkLaws.

Section __.
Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Goal True.
  idtac "<clock_age_law>". idtac "<PrintAssumptions>". Print Assumptions clock_age_law. idtac "</PrintAssumptions>".
  idtac "<clock_spin_law>". idtac "<PrintAssumptions>". Print Assumptions clock_spin_law. idtac "</PrintAssumptions>".
  idtac "<clock_step_law>". idtac "<PrintAssumptions>". Print Assumptions clock_step_law. idtac "</PrintAssumptions>".
  idtac "<star_init_clock_bound>". idtac "<PrintAssumptions>". Print Assumptions star_init_clock_bound. idtac "</PrintAssumptions>".
  idtac "<init_config_ages>". idtac "<PrintAssumptions>". Print Assumptions init_config_ages. idtac "</PrintAssumptions>".
  idtac "<gettime_age_law>". idtac "<PrintAssumptions>". Print Assumptions gettime_age_law. idtac "</PrintAssumptions>".
  idtac "<gettime_spin_law>". idtac "<PrintAssumptions>". Print Assumptions gettime_spin_law. idtac "</PrintAssumptions>".
  idtac "<wait_bound_law>". idtac "<PrintAssumptions>". Print Assumptions wait_bound_law. idtac "</PrintAssumptions>".
  idtac "<wait_reset_law>". idtac "<PrintAssumptions>". Print Assumptions wait_reset_law. idtac "</PrintAssumptions>".
  idtac "<ctl_age_law_fails>". idtac "<PrintAssumptions>". Print Assumptions ctl_age_law_fails. idtac "</PrintAssumptions>".
  idtac "<ctl_spin_law_fails>". idtac "<PrintAssumptions>". Print Assumptions ctl_spin_law_fails. idtac "</PrintAssumptions>".
  idtac "<ctl_bound_law_fails>". idtac "<PrintAssumptions>". Print Assumptions ctl_bound_law_fails. idtac "</PrintAssumptions>".
  idtac "<ctl_reset_law_fails>". idtac "<PrintAssumptions>". Print Assumptions ctl_reset_law_fails. idtac "</PrintAssumptions>".
  idtac "<epoll_pwait_never_zero>". idtac "<PrintAssumptions>". Print Assumptions epoll_pwait_never_zero. idtac "</PrintAssumptions>".
  idtac "<nl_dump_law>". idtac "<PrintAssumptions>". Print Assumptions nl_dump_law. idtac "</PrintAssumptions>".
  idtac "<nl_send_queues_dump>". idtac "<PrintAssumptions>". Print Assumptions nl_send_queues_dump. idtac "</PrintAssumptions>".
  idtac "<siocgifindex_law>". idtac "<PrintAssumptions>". Print Assumptions siocgifindex_law. idtac "</PrintAssumptions>".
  idtac "<siocgifindex_lo_unchanged>". idtac "<PrintAssumptions>". Print Assumptions siocgifindex_lo_unchanged. idtac "</PrintAssumptions>".
  idtac "<valid_input_siocgifindex_lo_unchanged>". idtac "<PrintAssumptions>". Print Assumptions valid_input_siocgifindex_lo_unchanged. idtac "</PrintAssumptions>".
  idtac "<netlink_socket_law>". idtac "<PrintAssumptions>". Print Assumptions netlink_socket_law. idtac "</PrintAssumptions>".
  idtac "<dev_valid_name_127_0_0_1>". idtac "<PrintAssumptions>". Print Assumptions dev_valid_name_127_0_0_1. idtac "</PrintAssumptions>".
  idtac "<siocgifindex_finds_127_0_0_1>". idtac "<PrintAssumptions>". Print Assumptions siocgifindex_finds_127_0_0_1. idtac "</PrintAssumptions>".
  idtac "<ctl_dump_law_fails>". idtac "<PrintAssumptions>". Print Assumptions ctl_dump_law_fails. idtac "</PrintAssumptions>".
  idtac "<ctl_siocgif_law_fails>". idtac "<PrintAssumptions>". Print Assumptions ctl_siocgif_law_fails. idtac "</PrintAssumptions>".
  idtac "<ctl_socket_law_fails>". idtac "<PrintAssumptions>". Print Assumptions ctl_socket_law_fails. idtac "</PrintAssumptions>".
  idtac "<ctl_lo_launch_refused>". idtac "<PrintAssumptions>". Print Assumptions ctl_lo_launch_refused. idtac "</PrintAssumptions>".
  idtac "<ctl_dev_valid_name_slash>". idtac "<PrintAssumptions>". Print Assumptions ctl_dev_valid_name_slash. idtac "</PrintAssumptions>".
Abort.
End __.
