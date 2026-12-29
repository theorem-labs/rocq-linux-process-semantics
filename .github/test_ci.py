#!/usr/bin/env python3
"""Tests of the workflows under .github/workflows/ and the composite action
.github/actions/rocq-lane/action.yml, run as committed.

Gate job:
- ci.yml (`CI`): runs always, needs every job of its workflow but `prune`, which it sets
  aside, reads their results, passes when every job it needs succeeded and fails when any
  failed, was cancelled or was skipped. It reads no event, so a push to main and a pull
  request are judged alike; its cases carry labels: G1, every needed job succeeded, passes;
  G3, each failure, cancellation or skip of each needed job, fails.

Ceiling of ci.yml's lanes:
`ceiling` reads `timeout-minutes` of ci.yml `build`, one value for both lanes, and fails
when it is missing, is not an integer (a matrix expression or a string fails) or is above
90. GitHub cancels a lane that reaches it, and G3's `build cancelled` case shows that the
gate then fails.

Guards of every workflow (T1 to T3):
- T1: no file of .github/workflows/ starts on pull_request_target.
- T2: no workflow but rocq-dev.yml and opam-install.yml starts on schedule; review.lock.yml
  and issue-reply.yml exist, and no job `if:` and no `run-name` of either names schedule.
- T3: in each workflow that runs on pull_request (ci.yml, cache-cleanup.yml), each job whose
  `if:` can be true on a fork's pull request holds only read or none permissions and reads
  no secret; a job that holds a write permission runs on pull_request only for a branch of
  this repository, and reads no secret and holds no id-token there. ci.yml `build` runs on
  a fork's pull request and `prune` does not.

Caching and scheduling rows (C0 to C4):
- C0 (R1 inventory): reads every workflow under .github/workflows/ and
  .github/actions/rocq-lane/action.yml, lists every job that compiles Rocq, checks that the
  list is ci.yml `build`, rocq-dev.yml's job and opam-install.yml's job (named apart), and
  that every listed job other than opam-install.yml's restores a dune cache whose key ends in
  a git tree from `git rev-parse`.
- C1 (R1 saves): evaluates each workflow's `on:`, job `if:`, caller `save:` input, and
  composite save `if:` across push (main and other branch), pull_request (this repo and
  fork), workflow_dispatch (person), and schedule. Checks that ci.yml `build` saves `-main-`
  on a push to main and only then, and `-pr-` on a pull request from this repo and only
  then; rocq-dev.yml saves only on schedule; nothing saves on a fork's pull request; and no
  unknown job saves a cache (opam-install.yml's saves opam's downloads: C3).
- C2 (R1 keys): runs the composite action's `keys` step in a two-commit scratch git repo
  with a stand-in `docker` for each pair of ci.yml `build`'s matrix and each save/event
  combination; checks that only the `keys` step holds literal `dune-` keys, that every key
  and prefix names the image digest and changes when the digest moves, that `keys` fails
  when no digest is read, and that restore-base/restore-pr/save keys, prefixes, paths and
  the digest-pinned `custom_image` match the contract. For each lane of each caller of the
  composite, on each event that starts the caller (ci.yml: push, pull_request; rocq-dev.yml:
  schedule), as the caller's `with:` sets the inputs: on a push restore-base's last restore
  key is the legacy prefix, `dune-build-<lane>-`; on every other event `legacy-prefix` is
  empty and restore-base's restore keys, as evaluated, hold no `dune-build-` key. Then, from
  the files as committed, for each pair of ci.yml `build`'s matrix: `build`'s save key on a
  push of the repo's first commit A equals its first restore's key on a pull request whose
  merge commit, the second, has A as HEAD^1. Last, that `build` checks out with
  `fetch-depth: 2`.
- C3 (R3 and R4 triggers and opam-install): checks ci.yml has no workflow_dispatch, dev
  lane or opam install job; rocq-dev.yml and opam-install.yml trigger only on one schedule;
  no workflow depends on either; and opam-install.yml matches the contract (OCaml 5.3, opam
  pin add, `Use the installed packages` verbatim from 42659b1, `DUNE_CACHE: disabled`, no
  cache but that of opam's downloads).
- C4 (prune): checks that the prune jobs of ci.yml and rocq-dev.yml each hold
  `actions: write`, check out no pull-request file, and, run against a stand-in `gh` and
  `.github/cache-prune.sh`, pass the exact lane-and-kind prefixes (without the digest or
  tree) for keys ending in the tested tree.

Job runner (H0), for the rows of issue-reply.yml and of review.lock.yml: `run_jobs` runs the jobs of a workflow that a
case names, each after the jobs it needs, with the results and outputs that the case gives for the jobs it does not run;
when the case runs safe_outputs, a job that no `needs` orders before it runs after it (k2). It evaluates each job's
`if:` against the case's context with the results and outputs of the jobs it needs, and then each step's `if:` with the
outputs of the steps before it; an `if:` that names no status function also needs each of those jobs, or each step
before it, to have succeeded, as GitHub's implied success() does. A job that the case stands in for (gh-aw's own jobs)
gets its `if:` evaluated so, and ends with the result and outputs that the case gives it without running a step; where
safe_outputs ends so, the runner applies the add_labels and remove_labels items of the validated agent output to the
item's labels at its place, as gh-aw does after detection accepted the output. It runs each `run:` step under `bash
--noprofile --norc -eo pipefail`, with its env filled in by the evaluator, GitHub's variables, runner.temp, files of its
own for GITHUB_OUTPUT, GITHUB_STEP_SUMMARY and GITHUB_ENV (whose variables the steps after it get), and a stand-in `gh`
first on PATH. The stand-in answers each endpoint from the case, the successive calls of one endpoint with successive
answers where the case gives them, fails each call that the case marks to fail, answers a list of a workflow's runs
with the runs of the case that match its query (status, event and branch, as GitHub filters them), keeps the labels of
each item that the case gives (a GET answers them, a POST adds, a DELETE takes one off and, for a label that the item
does not carry, fails with gh's 404), keeps the check runs that the runs of a case share (a GET lists those of a commit,
a POST adds one with the next id as the App of its token, a PATCH changes one of that App), and records each call's
method as gh sends it, endpoint, fields, --input body and GH_TOKEN; `writes` picks the calls that write. The runner
stands in for actions/create-github-app-token, actions/upload-artifact and the download of the agent's output (the
case's raw safeoutputs.jsonl and validated agent_output.json, F11); any other `uses:` step in a job that runs fails the
row. It evaluates each job's job-level concurrency with the context of its `if:`. `interleave` runs the jobs of two or
more review runs of one head step by step in the order that a case asks for, as GitHub runs them: a job whose group a
started job of another run holds waits until that job ends. With queue max, all pending jobs remain; without it, a new
pending job replaces the earlier pending job. A job can be cancelled before any of its steps.

issue-reply.yml (I1 to I11), run in attempt 3 of run 4242 with GITHUB_REPOSITORY set to this repository and
github.token to a stub; the POST of the comment answers an id unless a row gives another answer:
- I1: on issue 7, which carries waits-on-theorem, a reply with a backtick, $(id), quotes, a CR, UTF-8, newlines and
  receipt-looking text posts as one comment, byte for byte and with the workflow's token. Then one DELETE removes the
  label, and no other call writes. No `run:` text holds an expression.
- I2: a reply that starts with @ and ends with a newline posts byte for byte, the newline included.
- I3: on an issue without waits-on-theorem, one comment posts, then one DELETE of that label answers 404 as gh does.
  Each of the three steps exits 0.
- I4: the number `7; id`, `0` or an empty string fails the post step before any call.
- I5: the file starts on workflow_dispatch alone, with exactly the inputs number, reply and request_id (an optional
  string, empty by default); its run-name is `reply #7` for number 7, and `reply #7 · <request_id>` when `legion gh`
  gives a request_id; its permissions are none at the top and issues: write on its one job, reply; it names no
  `secrets.`, no anthropic and no claude. Both token bindings are github.token.
- I6: on issue 7, which carries waits-on-theorem, where the DELETE fails with an error other than 404 (gh's own
  failure, HTTP 403 or HTTP 500), the removal step fails after the comment and the receipt, and shows the error.
- I7: a positive integer id in the POST's answer reaches the output comment_id of the post step unchanged.
- I8: an id that is missing, a string, zero, negative, fractional, null or a boolean fails the post step. The step
  has no output, and the receipt and the DELETE do not run.
- I9: the receipt step prints exactly one frame with the run, the attempt and the POST's comment id, and no reply
  text. It runs before the label removal, and its frame stays when the removal fails.
- I10: the job reply is named Post the reply. Its three steps have the shared names, ids, order and input bindings.
  Only the post step receives REPLY. The receipt and the removal run after a failure or a cancellation when the post
  step gave a comment_id, and never without one.
- I11: an invalid run id, run attempt or comment id fails the receipt step with no frame.

review-start.yml, which lets the review of a fork's pull request start (S1 to S3), its job run by the job runner:
- S1: it starts on workflow_run of CI, completed, alone, with no branches and no branches-ignore: with a `branches`
  filter GitHub starts no run for a fork's head. It has no permission, at the top or on its one job, start; it names no
  `secrets.` and no token, and has no `uses:`. Its title is the id of the CI run alone, which R22 reads.
- S2: a completed CI run of a fork's pull request ends the job with success, with no call: it dispatches nothing, since
  gh-aw's daily limit of AI Credits does not hold a run on workflow_dispatch.
- S3: a CI run of a branch of this repository and a CI run on push skip the job, with no call.

review.md and review.lock.yml (W1 to W7), read with yq; each row fails while a file that it reads does not exist:
- W1: one line for each value of review.md's frontmatter (name, run-name, on with the comment on its branches, roles
  and no skip-roles, on.permissions, on.steps, jobs.pre-activation.outputs, the plain jobs withdraw, verdict and draft
  with their runner, outputs and needs, if, concurrency, user-rate-limit, permissions, runs-on, engine with the four
  ids of its auth present, checkout, steps, tools and each key of safe-outputs, threat-detection's runner among them);
  and of the lock file: gh-aw v1.4.8 and strict in its header, the runners of agent and detection, the time limits, no
  issues: write in conclusion, no ANTHROPIC_API_KEY in its manifest, the files that the prompt runtime-imports, each of
  which exists, the values that the prompt gives the model (withdraw's import_key bound late in the agent job), and no
  `pr merge` and no `Enrollment review`.
- W2: no step checks out a pull request's code: no step checkout-pr, and no actions/checkout whose ref or repository
  comes from a pull request or from workflow_run.head_*.
- W3: each github-token of safe_outputs and conclusion is secrets.GITHUB_TOKEN, and neither names GH_AW_GITHUB_TOKEN.
- W4: the job graph, walked with the job runner, which stands in for each of gh-aw's jobs. With pre_activation's
  output act false, on each of the four events, only pre_activation runs and no gh call is made (k2 (k)). With act true
  and the task answer, activation, withdraw and the agent run, and withdraw makes no call that writes but its label
  calls.
- W5: only withdraw and verdict have an environment, post, and no job that has one holds id-token: write; review.md
  sets no safe-outputs.environment (k1 (11)).
- W6: verdict needs detection and withdraw, draft needs pre_activation, agent and detection, and the `if:` of each holds
  gh-aw's detection condition; withdraw needs no job that runs after activation and its `if:` holds no detection
  condition; each of the three has timeout-minutes 10; and the agent needs withdraw (k1 (12)).
- W7: the conditions of the waiver of CI rule 9 under which review.lock.yml sets no `cache-mode` at its top, for which
  gh-aw v1.4.8's frontmatter has no key, each failure naming its condition: issue-reply.yml sets `cache-mode: none` at
  its top; condition 2, no actions/checkout step has a ref or a repository input, no `run:` names refs/pull/ or `gh pr
  checkout` or fetches a head with git, and the agent job sets `cache-mode: read`; condition 3, the engine of detection
  starts from a `run:` step, the file names none of ACTIONS_RUNTIME_TOKEN, ACTIONS_RESULTS_URL and ACTIONS_CACHE_URL,
  and no step of detection writes GITHUB_ENV; condition 4, no step uses actions/cache, actions/cache/restore or
  actions/cache/save, and each setup action is actions/setup-node with package-manager-cache false; condition 6, no
  actions/download-artifact step has a run-id, repository or github-token input; condition 7, the agent's engine runs
  with --permission-mode dontAsk and allows exactly the Bash commands cat, date, echo, grep, head, ls, printf, pwd,
  safeoutputs, sort, tail, uniq, wc and yq.

The step that resolves the item (R1 to R22), the step with the id resolve of pre_activation in review.lock.yml, run by
the job runner as pre_activation with that step alone, on an event as GitHub gives it (the github context, and
GITHUB_REF, GITHUB_REPOSITORY and GITHUB_EVENT_NAME from it), with the stand-in gh answering from fixtures of GitHub's
answers (F1 to F10), each row reading its outputs:
- R1, k2 (l): workflow_run of a fork's head whose run lists no pull request resolves the one open pull request into main
  with that head commit, head repository and head branch: act true, task review, its number and that head.
- R2: a run of CI on push, or a fork's run with the event push: act false.
- R3: no open pull request with that head, or two: act false.
- R4: the one pull request with that head into another branch, or from another head repository or head branch: act
  false.
- R5: workflow_run of an open pull request whose author has the permission read: act true.
- R6: its author has admin, or write for the role write or maintain: act false, and then pre_activation alone runs and
  no gh call is made.
- R7, k2 (j): workflow_dispatch that an admin starts for a pull request whose author reads read: act true, and
  activation runs.
- R8, k2 (k), in two forms, a pull request and an issue whose author reads write, on workflow_dispatch that an account
  with read starts and, for the issue, on issue_comment by its author: act false, and no later job runs, makes a gh
  call, a label call included, or uploads an artifact.
- R9: the author is a GitHub App (type Bot, permission none), of a pull request or of an opened issue: act false.
- R10: issue_comment by the author of an open outside pull request: act true, task answer, and its head.
- R11: issue_comment by another account, by an App, or by an App on its own pull request: act false.
- R12: issue_comment on a closed issue or a closed pull request: act false.
- R13, k2 (ab) and (ad): issue_comment by the author of an open outside issue whose only comment of github-actions[bot]
  is gh-aw's, with both markers, and no successful run `reply #7`: act false; with also a comment of github-actions[bot]
  that holds neither marker: act true.
- R14: issues opened by an outside author: act true, task draft, kind issue, no head; workflow_dispatch of an outside
  issue: task draft before its first reply posted, task answer after it, by a comment that holds neither marker or by a
  successful run `reply #7`.
- R15: GITHUB_REF refs/heads/MAIN or refs/heads/legion/OSSV-1268.facts: act false.
- R16: each read of the step, failing in turn, ends it non-zero with no output act true; its outputs are exactly act,
  task, kind, number and head, and pre_activation exposes each; each gh call carries github.token as GH_TOKEN; its
  script holds no ${{ }} and it names no secret.
- R17, k2 (ac): as k2 (ab), with also a successful workflow_dispatch run on main whose comment holds both markers,
  titled `reply #7` or `reply #7 · <request_id>`: act true. Titled `reply #7` and another ending: act false.
- R18, k2 (ae) to (ag): a pull request into main from this repository's branch release/v1.2.3, of theorem-publisher[bot]
  or of an author who reads read, on workflow_run and on workflow_dispatch: act false, and then pre_activation alone
  runs and no gh call is made; a fork's pull request from its branch release/x by an author who reads read: act true,
  task review, and withdraw makes its label calls.
- R19: as R17, where the one successful run `reply #7` of issue-reply.yml is a fork's pull request's run on
  pull_request, from its branch main, or a workflow_dispatch run on another branch than main: act false, where R17's
  run gives act true.
- R20, k2 (aj): as R13's first case, with also a comment of github-actions[bot] that holds one of gh-aw's two markers
  alone, in two forms, one for each marker: act false in both.
- R21: workflow_dispatch for an outside pull request into another base stops before activation or any later write;
  the same pull request into main activates.
- R22: workflow_run of a successful run of review-start.yml acts on the CI run whose id is its title, as R1 does on that
  run itself: a fork's open pull request with that head gets its review, and an older head, or a CI run on push, gives
  act false. A skipped run of review-start.yml gives act false with no call. A title that is not a whole number, or a
  failed read of the run, fails the step with no output.

The plain jobs of review.lock.yml (X1 to X7, V1 to V23, D1 to D9, L1 to L5, N1 to N19), each run with the job runner
after pre_activation ends with the outputs of the resolve step, with gh-aw's jobs that they need stood in for. In the X,
V and D rows, "writes" and "none" count the calls on the check run repo-pairs/import-approved and the artifacts, not
withdraw's mark, the check run repo-pairs/review-run that it makes on each review run of a head with the key; L1 to L5
read withdraw's label calls. Case (a): the review of head H of pull request 7, whose two changed files, as the
comparison of its base commit with H lists them, are Markdown, one review_verdict item pass in the agent's output,
detection accepting it, the key in post (a stub), and no earlier check run on H. Each row that wants nothing to be
written holds only beside its base case, in which the job writes.
- X1 to X4, k2 (m) to (q): from H with an earlier success check run repo-pairs/import-approved of App 5447700 (F12),
  with the verdict person, blocking, a threat, no review_verdict item, or the agent's result failure: withdraw makes
  one PATCH of it to neutral with the App's token and nothing makes a POST; after a threat or a failed agent verdict
  does not run.
- X5: no key: withdraw and verdict write nothing and succeed. X6: an earlier success of another App, or none: no PATCH.
- X7: the task answer: withdraw makes no call but its label calls and the agent runs; the read of the check runs
  failing: withdraw fails, makes no PATCH, and the agent does not start.
- V1, k2 (a): verdict makes one POST of repo-pairs/import-approved on H, external_id 7:H, conclusion success, with the
  App's token, and both jobs succeed. V2 to V7, k2 (b) to (g): a .v file, the verdict person, blocking, the first head
  moved even if a later read would give H, a threat (verdict's compiled `if:` false), or no key: none.
- V8 to V12: a rename from x.v to x.md, 301 changed files of which the comparison lists 300, the task answer, or two
  items: none; an item that names item_number 8: the check run still names 7:H; the read of the files failing: verdict
  fails.
- V13, k2 (r): from H with an earlier approval: withdraw's PATCH to neutral, then verdict's POST.
- V14 to V16, k2 (s), (t) and (w): raw and validated output that differ: verdict reads the validated output alone.
- V17 to V20, k2 (ak) to (an), each none: pulls/7 at another head at its second read, after the read of the files;
  .github/review.md the one changed file, or renamed to docs/review.md; pulls/7/files with Markdown files alone while
  the comparison lists a .v file; a rename of notes.txt to notes.md.
- V21 to V23: a pull request into another base, or a closed pull request: no approval; a base given as the mutable
  reference main rather than a commit: verdict fails before reading the comparison. Each has a passing main baseline.
- D1, k2 (h): draft for issue 7 in run 99, where the resolve step gives the number 7 and the task draft, with the draft
  T (a backtick, $(id), a line --- and a last newline): one artifact issue-draft-7 with issue-draft.txt, `issue: 7`,
  `run: 99`, `---`, then T byte for byte. D2, D4 and D5, as k2 (h): a threat (draft's compiled `if:` false), the task
  review of a pull request by hand, two drafts or none. D3, k2 (ah): the item names item_number 8: still 7. D6 and D7,
  k2 (u) and (v): raw and validated output that differ: draft reads the validated output alone. D8, k2 (ai): the task
  answer, with one draft: no artifact. D9, as k2 (h): the resolve step gives 12 while the event names 7: issue-draft-12.
- L1 to L4, k2 (x) to (aa): pull request 7 and issue 7, each with waits-on-author and no key in post: after a threat,
  a failed or a cancelled agent, the item carries waits-on-theorem alone, which withdraw wrote with the workflow's own
  token; after safe outputs that gh-aw accepts, the labels that they set: waits-on-author alone, or none.
- L5: pull request 7 and issue 7, each with no label and no key in post: withdraw's DELETE of waits-on-author answers
  404, as gh does, and withdraw and the agent succeed, the item carrying waits-on-theorem alone; with waits-on-author
  and that DELETE failing with another error, withdraw fails at that step, shows the error, and the agent does not
  start.
- N1 to N15, k2 (ao) to (bc): two or more review runs of H on shared check runs, each step by step in the order that
  its case asks for (interleave), the older run A on workflow_run and the newer B by hand: a newer mark at A's first
  read, from a B still running or with a person verdict: none (N1); a newer mark at A's second read: A's POST, then
  its PATCH to neutral (N2); B's start job after A's approval: its PATCH of it, then its mark (N3); A with a person
  verdict, then B: B's approval stands (N4); withdraw's PATCH of each earlier approval before its mark (N5); a newer
  review-run of another App: A's approval stands (N6); a start job after B's approval, which has a higher id than B's
  mark: its PATCH of it, then its mark (N7); A's verdict cancelled after its POST while B's start job waits on the
  group: B's PATCH of it (N8); B's start job stopped between its two steps that write check runs, in the lock file's
  order: no approval, A's mark the newest (N9); the groups of withdraw and verdict, review-state-H for a pull request
  and review-state-7 for an issue (N10); pull requests 7 and 8 on H, with 7's start job in the middle of 8's jobs as
  the case asks: the group runs it whole first, and 8's approval stands under 8's newest mark (N11); A's verdict run
  again alone in a second attempt: none under a newer mark, one approval under its own (N12); an issues run: no call
  on a check run, both groups review-state-7 (N13); a delayed start job of an older head G: its mark on G alone, group
  review-state-G, H unchanged (N14); withdraw run again with the jobs that need it: a PATCH, a new mark above each mark
  of H, and that attempt's approval (N15).
- N16, k2 (bd): A has a mark; B stops between its take-back and its mark, having found no approval to take back;
  A then passes and its approval stands under its still-newest mark.
- N17, k2 (be): A's failed agent is run again without withdraw after B passed; A's retained older mark and person
  verdict neither write a mark nor change B's approval.
- N18: two jobs waiting behind a third keep their places in each job's queue. A pending start job still takes back
  and marks, and a pending verdict still approves under its newest mark, despite a later pending job of the same group.
- N19: a verdict given the invalid retained mark 0 fails before reading the marks or writing an approval; with the
  actual retained mark from withdraw it passes.

ci.yml's `checks` job runs this file, so a change that breaks a case fails `CI`.

    python3 .github/test_ci.py        from any directory; prints each case.

No network is used. Needs python3, bash, git, jq and yq (mikefarah's, as GitHub's runners have).
"""
import fnmatch
import hashlib
import itertools
import json
import os
import re
import shlex
import shutil
import stat
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
WORKFLOWS_DIR = os.path.join(HERE, "workflows")
ACTION_PATH = os.path.join(HERE, "actions", "rocq-lane", "action.yml")

# Literal text of `Use the installed packages` in ci.yml at 42659b1 (lines 341-352).
OPAM_USE_INSTALLED_RUN = (
    "opam exec -- rocq --version\n"
    "cat > \"$RUNNER_TEMP/Use.v\" <<'EOF'\n"
    "From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.\n"
    "From LinuxProcessSemantics.Common Require Import ShapeAlg.\n"
    "From LinuxProcessSemantics.Examples.rwx_flag_ns Require Import Proof.\n"
    "Check Proof.strong_universal.\n"
    "EOF\n"
    "opam exec -- rocq c \"$RUNNER_TEMP/Use.v\"\n"
    "opam exec -- elf-snapshot --help > /dev/null\n"
    "opam exec -- gen-fd-lemmas --help > /dev/null\n"
)

REPO = "theorem-labs/rocq-linux-process-semantics"
FORK = "alice/rocq-linux-process-semantics"
# The stub that the rows of issue-reply.yml and of review.lock.yml give as github.token, the workflow's own token.
WORKFLOW_TOKEN = "workflow-token-stub"
COMPOSITE_USES = "./.github/actions/rocq-lane"
DIGEST_A = "a" * 64
DIGEST_B = "b" * 64
# The most minutes that ci.yml `build` may set as its `timeout-minutes`.
BUILD_TIMEOUT_MAX = 90
# The types of pull_request on which GitHub runs a workflow whose pull_request names none (GitHub's docs, "Events that
# trigger workflows").
DEFAULT_PULL_REQUEST_TYPES = ["opened", "synchronize", "reopened"]
# T2: the only workflows that may start on a schedule, and the workflows of the review, which must exist and whose job
# `if:` and `run-name` may not name schedule.
SCHEDULED_WORKFLOWS = ("rocq-dev.yml", "opam-install.yml")
REVIEW_WORKFLOWS = ("review.lock.yml", "issue-reply.yml")
# I1 to I11: the workflow that posts an approved reply.
ISSUE_REPLY = "issue-reply.yml"
# S1 to S4: the workflow that starts the review of a fork's pull request.
REVIEW_START = "review-start.yml"
# W1 to W7: the review workflow, the lock file that gh-aw v1.4.8 compiles from it, and the events it starts on.
REVIEW_MD = os.path.join(WORKFLOWS_DIR, "review.md")
REVIEW_LOCK = "review.lock.yml"
REVIEW_EVENTS = ("workflow_run", "workflow_dispatch", "issues", "issue_comment")
# The request_id that `legion gh` gives a run by hand: 16 lowercase hex digits, which the run's title ends with.
REQUEST_ID = "0123456789abcdef"
# Any id: the compiled `if:` of activation compares the repository of a workflow_run with github.repository_id.
REPO_ID = 1
# The plain jobs of the frontmatter's `jobs:`, which the job runner runs; W4 stands in for each other job but
# pre_activation. The jobs that run after activation, of which withdraw needs none (k1 (3) and (12)).
PLAIN_JOBS = ("withdraw", "verdict", "draft")
AFTER_ACTIVATION = ("agent", "detection", "safe_outputs", "verdict", "draft", "conclusion")
# The outputs of the step that resolves the item, which jobs.pre-activation.outputs exposes.
RESOLVE_OUTPUTS = ("act", "task", "kind", "number", "head")
# The ids of engine.auth that W1 finds present; it does not read their values.
AUTH_IDS = ("federation-rule-id", "organization-id", "service-account-id", "workspace-id")
# The Linux and QEMU that the agent job's step "Gather the Linux and QEMU source" fetches, and the parts of its script
# that put them in .review/linux and .review/qemu with each agent file removed.
LINUX_COMMIT = "1f99e9ab748fc5c32120de9c4eca31abfe54a4d5"
QEMU_COMMIT = "e3ad0582fdcec5c194835b0b4e8342cdc197b5cb"
GATHER_PARTS = (
    "out=.review",
    'fetch "$out/linux" "$LINUX_URL" "$LINUX_COMMIT"',
    'fetch "$out/qemu" "$QEMU_URL" "$QEMU_COMMIT"',
    "-iname 'CLAUDE*.md' -o -iname 'AGENTS*.md' -o -iname .claude",
)
# What the comment on on.workflow_run.branches says, and the decision it links.
BRANCHES_SAYS = "`a?**` matches every branch name, as `**` does"
BRANCHES_DECISION = "dispatch://OSSV-1268/comment/a6fe6e24-0a99-4658-b5de-c6604ba4ffa5"
# The keys of safe-outputs: no environment, no jobs and no other safe output.
SAFE_OUTPUT_KEYS = ("github-token", "timeout-minutes", "report-failure-as-issue", "report-issues", "report-incomplete",
                    "threat-detection", "needs", "submit-pull-request-review", "create-pull-request-review-comment",
                    "add-comment", "add-labels", "remove-labels", "scripts")
# The runner of each job that review.md pins by its OS version: the plain jobs, the agent (runs-on) and detection
# (safe-outputs.threat-detection.runs-on). gh-aw's other jobs run on ubuntu-slim.
RUNNER = "ubuntu-24.04"
# The files that the prompt imports at run time: the rules files, the three skills and the reference and example files
# that they name (not write-to-maintainer/judge.md).
RUNTIME_IMPORTS = (
    ".github/review.md",
    ".github/review-answer.md",
    ".github/review/skills/asd-ste100/SKILL.md",
    ".github/review/skills/asd-ste100/references/writing-rules.md",
    ".github/review/skills/asd-ste100/examples/before-after.md",
    ".github/review/skills/ce-noslop/SKILL.md",
    ".github/review/skills/ce-noslop/references/patterns.md",
    ".github/review/skills/ce-noslop/references/terminology.md",
    ".github/review/skills/write-to-maintainer/SKILL.md",
)
# What the prompt gives the model: the outputs of the resolve step and withdraw's import_key, the words of the rules
# files for a key that withdraw does not find, and the two script tools.
PROMPT_PARTS = tuple(f"${{{{ needs.pre_activation.outputs.{k} }}}}" for k in ("task", "kind", "number", "head")) + (
    "${{ needs.withdraw.outputs.import_key }}", "the import key is absent", "`review_verdict`", "`issue_draft`")
# gh-aw's condition on a plain job that needs detection: detection accepted the agent's output.
DETECTION_CONDITIONS = ("needs.detection.result == 'success'", "needs.detection.outputs.detection_success == 'true'")
# A step's ref or repository that names a pull request's code (W2).
PR_CODE_RE = re.compile(r"pull_request|workflow_run\.head_|head_ref|\.head\.(?:sha|ref)|refs/pull/")
# The label calls of an item that withdraw makes on every run for an outside item, with or without a query.
LABEL_CALL_RE = re.compile(rf"^repos/{re.escape(REPO)}/issues/[0-9]+/labels(?:/[^/?]+)?(?:\?.*)?$")
# W7: the Bash commands that the agent's engine may run, none of which runs a file: tools.bash of review.md, gh-aw's own
# date, echo, printf, pwd and yq, and the tool safeoutputs. The names by which a step reaches the Actions cache service.
# What a `run:` names to fetch a pull request's ref, a line of it that fetches with git, and what names a head or a pull
# request on such a line or in the step's env, through which an expression reaches a script.
AGENT_BASH = ("cat", "date", "echo", "grep", "head", "ls", "printf", "pwd", "safeoutputs:*", "sort", "tail", "uniq",
              "wc", "yq")
CACHE_SERVICE_NAMES = ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "ACTIONS_CACHE_URL")
PR_REF_RE = re.compile(r"refs/pull/|\bgh\s+pr\s+checkout\b")
GIT_FETCH_RE = re.compile(r"^.*\bgit\b.*\b(?:fetch|clone|pull)\b.*$", re.M)
HEAD_RE = re.compile(r"head|pull/|pull_request", re.I)
# H0: the actions that the job runner stands in for, by the part of a step's `uses:` before its `@`, and the token that
# the stand-in of actions/create-github-app-token puts out. A job that runs a step of any other action fails its row, so
# that a new step cannot pass unseen.
APP_TOKEN_ACTION = "actions/create-github-app-token"
APP_TOKEN = "app-token-stub"
UPLOAD_ACTION = "actions/upload-artifact"
DOWNLOAD_ACTION = "actions/download-artifact"
# gh-aw's download of the agent's output, the one download that the runner stands in for, and the two files that it puts
# in place: the agent's raw tool calls and the output that gh-aw validated.
AGENT_OUTPUT_PATTERN = "{agent,agent-output-fallback}"
AGENT_OUTPUT_FILES = ("safeoutputs.jsonl", "agent_output.json")
# The answer of an endpoint whose call of the stand-in gh fails; GhFails, a string, is such an answer that makes gh
# print the string on stderr, as it does for a status that it reports.
GH_FAIL = object()


class GhFails(str):
    """The answer of an endpoint whose call fails with this text on stderr."""


# The id of the OSS Verify App, whose check runs repo-pairs/import-approved the import reads, and of the App of GitHub
# Actions, whose token is github.token (F12). The stand-in gh makes each check run that a POST asks for as the App of
# the token that the call carries: the token of the stand-in of actions/create-github-app-token, or github.token.
OSS_VERIFY_APP_ID = 5447700
GITHUB_ACTIONS_APP_ID = 15368
TOKEN_APPS = {APP_TOKEN: OSS_VERIFY_APP_ID, WORKFLOW_TOKEN: GITHUB_ACTIONS_APP_ID}
# What the job runner sends to a job that has started, before the step that it would run next, to end it as GitHub
# cancels a job (JobRunner.cancel), and the move of interleave that does so.
CANCEL = "cancel"


class Answers(tuple):
    """The answers of the successive calls of one endpoint, each JSON, for the stand-in gh of the job runner: the nth
    call gets the nth answer, and each call after the last answer gets the last."""


# The variables that GitHub sets for each step, and the context that each one comes from.
RUNNER_VARIABLES = (
    ("GITHUB_REPOSITORY", "github.repository"),
    ("GITHUB_EVENT_NAME", "github.event_name"),
    ("GITHUB_REF", "github.ref"),
    ("GITHUB_REF_NAME", "github.ref_name"),
    ("GITHUB_SHA", "github.sha"),
    ("GITHUB_RUN_ID", "github.run_id"),
    ("GITHUB_RUN_ATTEMPT", "github.run_attempt"),
    ("GITHUB_ACTOR", "github.actor"),
)
# A job's or a step's `if:` that names none of these functions is GitHub's success() && (if).
STATUS_FUNCTION_RE = re.compile(r"\b(?:success|failure|cancelled|always)\s*\(")
# Commands or actions that identify a job compiling Rocq (R1's class).
COMPILE_RUN_RE = re.compile(
    r"\b(?:dune\s+build|dune\s+rules|opam\s+pin\s+add|rocq\s+c(?:ompile)?)\b"
)
COMPILE_USES_PREFIXES = (
    "rocq-prover/docker-opam-action",
    COMPOSITE_USES,
)

# Events evaluated by C1.
C1_EVENTS = (
    ("push-main", {
        "github.event_name": "push",
        "github.ref": "refs/heads/main",
        "github.ref_name": "main",
        "github.repository": REPO,
        "github.event.repository.default_branch": "main",
    }),
    ("push-other", {
        "github.event_name": "push",
        "github.ref": "refs/heads/feature",
        "github.ref_name": "feature",
        "github.repository": REPO,
        "github.event.repository.default_branch": "main",
    }),
    ("pr-repo", {
        "github.event_name": "pull_request",
        "github.ref": "refs/pull/42/merge",
        "github.ref_name": "42/merge",
        "github.base_ref": "main",
        "github.head_ref": "feature",
        "github.repository": REPO,
        "github.event.pull_request.head.repo.full_name": REPO,
        "github.event.repository.default_branch": "main",
    }),
    ("pr-fork", {
        "github.event_name": "pull_request",
        "github.ref": "refs/pull/43/merge",
        "github.ref_name": "43/merge",
        "github.base_ref": "main",
        "github.head_ref": "patch-1",
        "github.repository": REPO,
        "github.event.pull_request.head.repo.full_name": FORK,
        "github.event.repository.default_branch": "main",
    }),
    ("dispatch-person", {
        "github.event_name": "workflow_dispatch",
        "github.ref": "refs/heads/main",
        "github.ref_name": "main",
        "github.repository": REPO,
        "github.event.repository.default_branch": "main",
    }),
    ("schedule", {
        "github.event_name": "schedule",
        "github.ref": "refs/heads/main",
        "github.ref_name": "main",
        "github.repository": REPO,
        "github.event.repository.default_branch": "main",
    }),
)

# Stand-in `docker` for steps that pull and inspect rocq/rocq-prover:<tag>: records pulls and
# answers `image inspect` with `["rocq/rocq-prover@sha256:<FAKE_DOCKER_DIGEST>"]` (or `[]` when
# FAKE_DOCKER_DIGEST is empty), failing if `inspect` runs before `pull`.
FAKE_DOCKER = r"""#!/usr/bin/env bash
set -euo pipefail
case "${1:-}" in
  pull)
    shift
    printf '%s\n' "$1" >> "$FAKE_DOCKER_PULLED"
    ;;
  image)
    shift
    [ "${1:-}" = inspect ] || { echo "stub docker: unsupported image subcommand: $*" >&2; exit 9; }
    shift
    ref=
    while [ $# -gt 0 ]; do
      case $1 in
        --format|-f) shift 2 ;;
        --format=*) shift ;;
        *) ref=$1; shift ;;
      esac
    done
    if ! grep -Fxq -- "$ref" "$FAKE_DOCKER_PULLED" 2>/dev/null; then
      echo "stub docker: inspect before pull for $ref" >&2
      exit 1
    fi
    if [ -n "${FAKE_DOCKER_DIGEST:-}" ]; then
      printf '["rocq/rocq-prover@sha256:%s"]\n' "$FAKE_DOCKER_DIGEST"
    else
      printf '[]\n'
    fi
    ;;
  *)
    echo "stub docker: unsupported subcommand: $*" >&2
    exit 9
    ;;
esac
"""
# Stand-in `gh` for C4: answers commit tree lookup and actions/caches listing with key/ref
# filtering, running real `jq` for `--jq`.
PRUNE_FAKE_GH = r"""#!/usr/bin/env bash
set -euo pipefail
[ "${1:-}" = api ] || { echo "stub gh: unsupported subcommand: $*" >&2; exit 9; }
shift
filter=.
endpoint=
while [ $# -gt 0 ]; do
  case $1 in
    --jq|-q) filter=$2; shift 2 ;;
    --paginate) shift ;;
    -H|-f|-F|--method|--input) shift 2 ;;
    *) endpoint=$1; shift ;;
  esac
done
path=${endpoint%%\?*}
query=
[[ "$endpoint" == *\?* ]] && query=${endpoint#*\?}
if [[ "$path" == */git/commits/* ]]; then
  jq -r "$filter" <<< "{\"tree\":{\"sha\":\"$FAKE_TREE\"}}"
  exit 0
fi
if [[ "$path" == */actions/caches ]]; then
  key_prefix=
  ref_want=
  IFS='&' read -ra parts <<< "$query"
  for part in "${parts[@]}"; do
    case $part in
      key=*) key_prefix=${part#key=} ;;
      ref=*) ref_want=${part#ref=} ;;
    esac
  done
  jq --arg kp "$key_prefix" --arg rw "$ref_want" '
    .actions_caches |= map(select(
      ($kp == "" or (.key | startswith($kp)))
      and ($rw == "" or (.ref // "") == "" or .ref == $rw)
    ))
  ' "$FAKE_CACHES_JSON" | jq -r "$filter"
  exit 0
fi
echo "stub gh: unexpected endpoint: $endpoint" >&2
exit 9
"""
# H0, the stand-in `gh` of the job runner, for `gh api` alone. It records each call in $STAND_IN_GH_CALLS, one JSON
# object a line: the method that gh sends (`how`: the one that the call names, else POST when it has fields or an
# --input, else GET), the endpoint, the fields (-f and -F, each as [flag, "name=value"]), the --input body (null without
# --input) and GH_TOKEN (null when it is not set). Then it answers from $STAND_IN_GH_API: the file <sha256 of the
# endpoint>.fail makes the call fail, with the file's text on stderr when it has any, and <sha256>.json is its answer,
# printed as gh prints it (with --jq, the filter's output). A GET of a list of a workflow's runs,
# actions/workflows/<file>/runs, answers from <sha256 of the endpoint without its query>.json, which holds each run of
# the case: it keeps the runs that match each of the query's status (a run's status or conclusion), event and branch (a
# run's head_branch), as GitHub filters them, so that a step that drops a filter of its read gets the runs that the
# filter leaves out. An endpoint that the case answers with Answers has the answers <sha256>.1.json, <sha256>.2.json and
# so on: its nth call gets the nth, and each later call the last. A call that writes and has no answer of its own gets
# {}; a read with no answer fails, so that a case names each endpoint that is read. It keeps the labels of each item n
# that the case gives in $STAND_IN_GH_LABELS/<n>.json, a list of names: a GET of issues/<n>/labels answers them in the
# shape of F9 (`gh api repos/theorem-labs/rocq-linux-process-semantics/issues/162/labels`, trimmed to `name`, the one
# field that the steps read, with the names of the item's labels), a POST adds the labels of its --input {"labels":
# [...]}, a DELETE of issues/<n>/labels/<name> takes that label off, and a DELETE of a label that the item does not
# carry fails as gh does then: exit 1 with `gh: Label does not exist (HTTP 404)` on stderr. When $STAND_IN_GH_CHECKS
# names a file (CheckRuns), it keeps there the check runs that the runs of a case share: a GET of
# commits/<sha>/check-runs answers those of that commit in F12's shape, only those of the query's check_name when it
# names one, and with filter=all each of them, else the newest of each name and App; a POST of check-runs adds the check
# run of its --input with the next id, made by the App of its GH_TOKEN ($STAND_IN_GH_TOKEN_APPS), and answers it; a
# PATCH of check-runs/<id> sets the fields of its --input. As gh does, a call fails with `(HTTP 404)` for an id that the
# file does not hold, and with `(HTTP 403)` for a write with the token of no App or a PATCH of a check run of another
# App.
STAND_IN_GH = r"""#!/usr/bin/env bash
set -euo pipefail
[ "${1:-}" = api ] || { echo "stand-in gh: unsupported subcommand: $*" >&2; exit 9; }
shift
method= endpoint= filter= has_input= input= silent=
fields=()
while [ $# -gt 0 ]; do
  case $1 in
    -X|--method) method=$2; shift 2 ;;
    -f|--raw-field|-F|--field) fields+=("$1" "$2"); shift 2 ;;
    --input) has_input=1; input=$2; shift 2 ;;
    -q|--jq) filter=$2; shift 2 ;;
    -H|--header) shift 2 ;;
    --paginate) shift ;;
    --silent) silent=1; shift ;;
    -*) echo "stand-in gh: unsupported flag: $1" >&2; exit 9 ;;
    *)
      [ -z "$endpoint" ] || { echo "stand-in gh: a second endpoint: $1" >&2; exit 9; }
      endpoint=$1; shift ;;
  esac
done
[ -n "$endpoint" ] || { echo "stand-in gh: no endpoint" >&2; exit 9; }
body=$(mktemp)
if [ -n "$has_input" ]; then
  if [ "$input" = - ]; then cat > "$body"; else cat -- "$input" > "$body"; fi
fi
fields_json='[]'
for ((i = 0; i < ${#fields[@]}; i += 2)); do
  fields_json=$(jq -c --arg flag "${fields[i]}" --arg field "${fields[i + 1]}" '. + [[$flag, $field]]' \
    <<< "$fields_json")
done
# The method that gh sends: the one that the call names, else POST when it has fields or an --input, else GET.
how=${method^^}
if [ -z "$how" ]; then
  how=GET
  if [ ${#fields[@]} -gt 0 ] || [ -n "$has_input" ]; then how=POST; fi
fi
jq -cn --arg method "$how" --arg endpoint "$endpoint" --argjson fields "$fields_json" \
  --arg has_input "$has_input" --rawfile input "$body" --arg has_token "${GH_TOKEN+1}" --arg token "${GH_TOKEN-}" \
  '{method: $method, endpoint: $endpoint, fields: $fields,
    input: (if $has_input == "" then null else $input end), token: (if $has_token == "" then null else $token end)}' \
  >> "$STAND_IN_GH_CALLS"
key=$(printf '%s' "$endpoint" | sha256sum)
key=${key%% *}
if [ -e "$STAND_IN_GH_API/$key.fail" ]; then
  if [ -s "$STAND_IN_GH_API/$key.fail" ]; then
    cat "$STAND_IN_GH_API/$key.fail" >&2
  else
    echo "stand-in gh: the call of $endpoint fails, as the case asks" >&2
  fi
  exit 1
fi
answer=$STAND_IN_GH_API/$key.json
if [ -e "$STAND_IN_GH_API/$key.1.json" ]; then
  calls=$STAND_IN_GH_API/$key.calls
  n=$(( $(cat "$calls" 2> /dev/null || echo 0) + 1 ))
  echo "$n" > "$calls"
  while [ ! -e "$STAND_IN_GH_API/$key.$n.json" ]; do n=$((n - 1)); done
  answer=$STAND_IN_GH_API/$key.$n.json
fi
path=${endpoint%%\?*}
query=
[[ $endpoint != *\?* ]] || query=${endpoint#*\?}
if [ "$how" = GET ] && [[ $path =~ ^repos/[^/]+/[^/]+/actions/workflows/[^/]+/runs$ ]]; then
  runs=$(printf '%s' "$path" | sha256sum)
  runs=$STAND_IN_GH_API/${runs%% *}.json
  [ -e "$runs" ] || { echo "stand-in gh: the case gives no runs for $path" >&2; exit 9; }
  status= event= branch=
  IFS='&' read -ra parts <<< "$query"
  for part in "${parts[@]}"; do
    case $part in
      status=*) status=${part#status=} ;;
      event=*) event=${part#event=} ;;
      branch=*) branch=${part#branch=} ;;
    esac
  done
  answer=$(mktemp)
  jq --arg status "$status" --arg event "$event" --arg branch "$branch" '.workflow_runs |= map(select(
      ($status == "" or .status == $status or .conclusion == $status) and ($event == "" or .event == $event)
      and ($branch == "" or .head_branch == $branch))) | .total_count = (.workflow_runs | length)' "$runs" > "$answer"
elif [[ $path =~ ^repos/[^/]+/[^/]+/issues/([0-9]+)/labels(/([^/]+))?$ ]] \
    && [ -e "$STAND_IN_GH_LABELS/${BASH_REMATCH[1]}.json" ]; then
  state=$STAND_IN_GH_LABELS/${BASH_REMATCH[1]}.json
  name=${BASH_REMATCH[3]}
  case $how:$name in
    GET:) ;;
    POST:)
      jq -e '.labels | type == "array" and all(type == "string")' "$body" > /dev/null \
        || { echo "stand-in gh: POST $endpoint takes {\"labels\": [names]}" >&2; exit 9; }
      jq --slurpfile request "$body" \
        'reduce $request[0].labels[] as $n (.; if any(.[]; . == $n) then . else . + [$n] end)' "$state" > "$state.new"
      mv "$state.new" "$state" ;;
    DELETE:?*)
      if ! jq -e --arg n "$name" 'any(.[]; . == $n)' "$state" > /dev/null; then
        echo "gh: Label does not exist (HTTP 404)" >&2
        exit 1
      fi
      jq --arg n "$name" 'map(select(. != $n))' "$state" > "$state.new"
      mv "$state.new" "$state" ;;
    *) echo "stand-in gh: unsupported label call: $how $endpoint" >&2; exit 9 ;;
  esac
  answer=$(mktemp)
  jq 'map({name: .})' "$state" > "$answer"
elif [ -n "${STAND_IN_GH_CHECKS:-}" ] \
    && [[ $path =~ ^repos/[^/]+/[^/]+/(commits/([^/]+)/check-runs|check-runs(/([0-9]+))?)$ ]]; then
  store=$STAND_IN_GH_CHECKS sha=${BASH_REMATCH[2]} id=${BASH_REMATCH[4]}
  app=$(jq -r --arg token "${GH_TOKEN-}" '.[$token] // empty' <<< "$STAND_IN_GH_TOKEN_APPS")
  unsupported() { echo "stand-in gh: unsupported check run call: $how $endpoint" >&2; exit 9; }
  missing() { echo "gh: Not Found (HTTP 404)" >&2; exit 1; }
  refused() { echo "gh: Resource not accessible by integration (HTTP 403)" >&2; exit 1; }
  answer=$(mktemp)
  case $how in
    GET)
      if [ -n "$sha" ]; then
        check_name= check_filter=
        IFS='&' read -ra parts <<< "$query"
        for part in "${parts[@]}"; do
          case $part in
            check_name=*) check_name=${part#check_name=} ;;
            filter=*) check_filter=${part#filter=} ;;
          esac
        done
        jq --arg sha "$sha" --arg name "$check_name" --arg filter "$check_filter" '[.check_runs[]
            | select(.head_sha == $sha and ($name == "" or .name == $name))]
          | if $filter == "all" then . else group_by([.name, .app.id]) | map(max_by(.id)) end
          | {total_count: length, check_runs: .}' "$store" > "$answer"
      elif [ -n "$id" ]; then
        jq -e --argjson id "$id" '.check_runs[] | select(.id == $id)' "$store" > "$answer" || missing
      else
        unsupported
      fi ;;
    POST)
      [ -z "$sha$id" ] || unsupported
      [ -n "$app" ] || refused
      jq -e 'type == "object" and (.name | type == "string") and (.head_sha | type == "string")' "$body" > /dev/null \
        || { echo "stand-in gh: POST $endpoint takes a check run with a name and a head_sha" >&2; exit 9; }
      jq --slurpfile run "$body" --argjson app "$app" \
        '.next_id as $id | .check_runs += [$run[0] + {id: $id, app: {id: $app}}] | .next_id += 1' "$store" \
        > "$store.new"
      mv "$store.new" "$store"
      jq '.check_runs[-1]' "$store" > "$answer" ;;
    PATCH)
      [ -n "$id" ] || unsupported
      jq -e 'type == "object"' "$body" > /dev/null \
        || { echo "stand-in gh: PATCH $endpoint takes an object" >&2; exit 9; }
      jq -e --argjson id "$id" 'any(.check_runs[]; .id == $id)' "$store" > /dev/null || missing
      jq -e --argjson id "$id" --arg app "$app" 'any(.check_runs[]; .id == $id and (.app.id | tostring) == $app)' \
        "$store" > /dev/null || refused
      jq --slurpfile change "$body" --argjson id "$id" \
        '.check_runs |= map(if .id == $id then . + ($change[0] | del(.id, .app, .head_sha)) else . end)' "$store" \
        > "$store.new"
      mv "$store.new" "$store"
      jq --argjson id "$id" '.check_runs[] | select(.id == $id)' "$store" > "$answer" ;;
    *) unsupported ;;
  esac
elif [ ! -e "$answer" ]; then
  if [ "$how" = GET ] || [ "$endpoint" = graphql ]; then
    echo "stand-in gh: the case gives no answer for $endpoint" >&2
    exit 9
  fi
  answer=$(mktemp)
  printf '{}' > "$answer"
fi
[ -z "$silent" ] || exit 0
if [ -n "$filter" ]; then jq -r "$filter" "$answer"; else cat "$answer"; fi
"""


def load_yaml(path, *flags):
    """The YAML file PATH as JSON, read with yq and the yq flags FLAGS."""
    r = subprocess.run(["yq", *flags, "-o=json", ".", path], capture_output=True, text=True, check=True)
    return json.loads(r.stdout)


def load(name):
    return load_yaml(os.path.join(WORKFLOWS_DIR, name))


def load_yaml_optional(path):
    """Load a YAML file with yq, returning None if the file does not exist."""
    return load_yaml(path) if os.path.isfile(path) else None


def load_action():
    """Load the composite action .github/actions/rocq-lane/action.yml, or None if absent."""
    return load_yaml_optional(ACTION_PATH)


def load_local_action(uses, default_action):
    """Load a local composite action referenced as `./path` from ROOT."""
    if uses == COMPOSITE_USES:
        return default_action
    if uses.startswith("./"):
        rel = uses[2:].split("@", 1)[0]
        for fname in ("action.yml", "action.yaml"):
            loaded = load_yaml_optional(os.path.join(ROOT, rel, fname))
            if loaded is not None:
                return loaded
    return None

def load_all_workflows():
    """Return sorted {filename: parsed_dict} for every *.yml/*.yaml under .github/workflows/."""
    out = {}
    if not os.path.isdir(WORKFLOWS_DIR):
        return out
    for fname in sorted(os.listdir(WORKFLOWS_DIR)):
        if fname.endswith((".yml", ".yaml")):
            out[fname] = load(fname)
    return out


def truthy(v):
    return v not in (None, False, "", 0)


def as_text(value):
    """VALUE as GitHub casts it to a string: null is empty, and a boolean is true or false."""
    if value is None:
        return ""
    if isinstance(value, bool):
        return "true" if value else "false"
    return str(value)


def evaluate(expression, ctx):
    """A GitHub Actions expression, with or without ${{ }}, as GitHub evaluates it for what these tests need: string,
    whole number, boolean and null literals, contexts looked up whole in ctx (a missing one is null), == and !=
    (strings compared without case), !, && and || (which give an operand, not a boolean), parentheses, and the
    functions endsWith, contains, format, success, cancelled, failure and always. contains is GitHub's: without case, a
    string in a string, or an item of a list. ctx["success"] is success()'s answer (True when absent), ctx["cancelled"]
    is cancelled()'s and ctx["failure"] is failure()'s (each False when absent)."""
    text = expression.strip()
    if text.startswith("${{") and text.endswith("}}"):
        text = text[3:-2]
    tokens = re.findall(r"\s*('(?:[^']|'')*'|&&|\|\||==|!=|!|\(|\)|,|[0-9]+(?![A-Za-z_])|[A-Za-z_][A-Za-z0-9_.\-]*)", text)
    assert "".join(tokens).replace(" ", "") == re.sub(r"\s+", "", text), text
    toks = [t.strip() for t in tokens]
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def take(want=None):
        t = toks[pos[0]]
        assert want is None or t == want, (t, want, text)
        pos[0] += 1
        return t

    def eq(a, b):
        a = "" if a is None else a
        b = "" if b is None else b
        if isinstance(a, str) and isinstance(b, str):
            return a.lower() == b.lower()
        return a == b

    def primary():
        t = take()
        if t == "(":
            v = disjunction()
            take(")")
            return v
        if t == "!":
            return not truthy(primary())
        if t.startswith("'"):
            return t[1:-1].replace("''", "'")
        if t.isdigit():
            return int(t)
        if t in ("true", "false"):
            return t == "true"
        if t == "null":
            return None
        if peek() == "(":
            take("(")
            args = []
            while peek() != ")":
                args.append(disjunction())
                if peek() == ",":
                    take(",")
            take(")")
            if t == "endsWith":
                return str(args[0] or "").lower().endswith(str(args[1]).lower())
            if t == "contains":
                search, item = args
                if isinstance(search, list):
                    return any(eq(x, item) for x in search)
                return as_text(item).lower() in as_text(search).lower()
            if t == "format":
                return re.sub(r"\{(\d+)\}", lambda m: "" if args[1 + int(m.group(1))] is None
                              else str(args[1 + int(m.group(1))]), args[0])
            if t == "success":
                return bool(ctx.get("success", True))
            if t in ("cancelled", "failure"):
                return bool(ctx.get(t, False))
            if t == "always":
                return True
            raise AssertionError("no such function here: " + t)
        return ctx.get(t)

    def comparison():
        v = primary()
        while peek() in ("==", "!="):
            op = take()
            w = primary()
            v = eq(v, w) if op == "==" else not eq(v, w)
        return v

    def conjunction():
        v = comparison()
        while peek() == "&&":
            take()
            w = comparison()
            v = w if truthy(v) else v
        return v

    def disjunction():
        v = conjunction()
        while peek() == "||":
            take()
            w = conjunction()
            v = v if truthy(v) else w
        return v

    v = disjunction()
    assert pos[0] == len(toks), (toks[pos[0]:], text)
    return v


def interpolate(text, ctx):
    """A string with ${{ }} expressions in it, as GitHub fills it in (a concurrency group, say): a null is empty, and a
    boolean is true or false."""
    return re.sub(r"\$\{\{(.*?)\}\}", lambda m: as_text(evaluate(m.group(1), ctx)), text)


def eval_if(expr, ctx):
    """Evaluate a job or step `if:` condition under GitHub Actions rules."""
    if expr is None:
        return bool(ctx.get("success", True))
    if isinstance(expr, bool):
        return expr
    s = str(expr).strip()
    if s == "":
        return bool(ctx.get("success", True))
    if "${{" in s:
        if s.startswith("${{") and s.endswith("}}") and s.count("${{") == 1:
            return truthy(evaluate(s[3:-2], ctx))
        return truthy(interpolate(s, ctx))
    return truthy(evaluate(s, ctx))


def eval_value(val, ctx):
    """Evaluate a YAML scalar value (e.g. an action input or `with:` field) with `${{ }}`."""
    if val is None:
        return None
    if not isinstance(val, str):
        return val
    s = val.strip()
    if s.startswith("${{") and s.endswith("}}") and s.count("${{") == 1:
        v = evaluate(s[3:-2], ctx)
        return "" if v is None else v
    if "${{" in val:
        return interpolate(val, ctx)
    return val


def normalize_on(wf):
    """Return {event_name: config_dict_or_none} for a workflow's `on:` block."""
    on = wf.get("on")
    if isinstance(on, str):
        return {on: None}
    if isinstance(on, list):
        return {str(e): None for e in on}
    if isinstance(on, dict):
        return {str(k): v for k, v in on.items()}
    return {}


def _branch_matches(branch, patterns):
    return any(fnmatch.fnmatchcase(branch, str(p)) for p in patterns)


def workflow_starts(wf, event_ctx):
    """Return True if WF's `on:` triggers on EVENT_CTX."""
    on = normalize_on(wf)
    ev = event_ctx["github.event_name"]
    if ev not in on:
        return False
    cfg = on[ev]
    if cfg is None or not isinstance(cfg, dict):
        return True
    if ev == "push":
        branch = event_ctx["github.ref_name"]
        branches = cfg.get("branches")
        if branches is not None and not _branch_matches(branch, branches):
            return False
        ignored = cfg.get("branches-ignore")
        if ignored is not None and _branch_matches(branch, ignored):
            return False
        return True
    if ev == "pull_request":
        types = cfg.get("types")
        if types is not None and "synchronize" not in types and "opened" not in types:
            return False
        base = event_ctx.get("github.base_ref", "main")
        branches = cfg.get("branches")
        if branches is not None and not _branch_matches(base, branches):
            return False
        ignored = cfg.get("branches-ignore")
        if ignored is not None and _branch_matches(base, ignored):
            return False
        return True
    return True


def pull_request_types(wf):
    """The types of pull_request on which WF runs, whichever form its `on:` has: an empty set when it does not run on
    pull_request, and GitHub's default when its pull_request names no types."""
    on = normalize_on(wf)
    if "pull_request" not in on:
        return set()
    types = (on["pull_request"] or {}).get("types", DEFAULT_PULL_REQUEST_TYPES)
    return {types} if isinstance(types, str) else set(types)


def can_be_true(cond, github):
    """Whether the `if:` COND can be true for the GITHUB context and some result and outputs of the jobs it needs: each
    of those takes each word COND compares with, and the results GitHub gives; cancelled() both ways."""
    names = sorted(set(re.findall(r"\bneeds\.[A-Za-z0-9_-]+\.(?:outputs\.[A-Za-z0-9_-]+|result)\b", cond)))
    words = sorted(set(re.findall(r"'([^']*)'", cond)) | {"", "success", "failure", "skipped", "cancelled"})
    for values in itertools.product(words, repeat=len(names)):
        for cancelled in (False, True):
            ctx = dict(github, cancelled=cancelled)
            ctx.update(zip(names, values))
            if truthy(evaluate(cond, ctx)):
                return True
    return False


def matrix_entries(job):
    """Expand a job's strategy.matrix into a list of dicts (or [{}] if no matrix)."""
    matrix = ((job.get("strategy") or {}).get("matrix")) or {}
    if not isinstance(matrix, dict) or not matrix:
        return [{}]
    includes = matrix.get("include") or []
    base_keys = [k for k in matrix if k not in ("include", "exclude")]
    rows = []
    if base_keys:
        vals = [matrix[k] if isinstance(matrix[k], list) else [matrix[k]] for k in base_keys]
        rows = [dict(zip(base_keys, combo)) for combo in itertools.product(*vals)]
    rows += [dict(inc) for inc in includes if isinstance(inc, dict)]
    return rows or [{}]


def matrix_rocq_dune(job):
    """Return the list of (rocq, dune) string pairs from a job's matrix, or from a composite step's `with:`."""
    pairs = []
    for entry in matrix_entries(job):
        if "rocq" in entry and "dune" in entry:
            pairs.append((str(entry["rocq"]), str(entry["dune"])))
    if pairs:
        return pairs
    for step in job.get("steps") or []:
        uses = str(step.get("uses") or "")
        if uses.startswith("./"):
            w = step.get("with") or {}
            if "rocq" in w and "dune" in w:
                pairs.append((str(w["rocq"]), str(w["dune"])))
    return pairs


def _git(cwd, *args):
    """Run git in CWD with none of this machine's git configuration; return its stdout."""
    env = {
        "PATH": os.environ.get("PATH", ""),
        "HOME": cwd,
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": "/dev/null",
    }
    return subprocess.run(
        ["git", "-c", "user.name=t", "-c", "user.email=t@t", *args],
        cwd=cwd, env=env, capture_output=True, text=True, check=True,
    ).stdout.strip()


def make_scratch_repo():
    """Create a two-commit scratch git repo and return (tmpdir, head1_tree, head_tree)."""
    tmp = tempfile.mkdtemp(prefix="test-ci-git-")
    _git(tmp, "init", "-q", "-b", "main")
    with open(os.path.join(tmp, "a.txt"), "w", encoding="utf-8") as f:
        f.write("commit 1\n")
    _git(tmp, "add", "a.txt")
    _git(tmp, "commit", "-q", "-m", "first")
    t1 = _git(tmp, "rev-parse", "HEAD^{tree}")
    with open(os.path.join(tmp, "b.txt"), "w", encoding="utf-8") as f:
        f.write("commit 2\n")
    _git(tmp, "add", "b.txt")
    _git(tmp, "commit", "-q", "-m", "second")
    t2 = _git(tmp, "rev-parse", "HEAD^{tree}")
    assert t1 != t2 and len(t1) == 40 and len(t2) == 40
    return tmp, t1, t2


def outputs(path):
    """The name=value and name<<delimiter pairs a step wrote to GITHUB_OUTPUT."""
    with open(path) as f:
        got, lines = {}, f.read().split("\n")
    i = 0
    while i < len(lines):
        line = lines[i]
        if "<<" in line and "=" not in line.split("<<")[0]:
            name, delim = line.split("<<", 1)
            j = lines.index(delim, i + 1)
            got[name] = "\n".join(lines[i + 1:j])
            i = j + 1
            continue
        if "=" in line:
            name, value = line.split("=", 1)
            got[name] = value
        i += 1
    return got


def run_step_for_outputs(step, ctx, repo_dir, event_name, digest=DIGEST_A):
    """Run a bash step in REPO_DIR with interpolated env and script; return its GITHUB_OUTPUT dict."""
    stub_dir = tempfile.mkdtemp(prefix="test-ci-step-")
    out_path = os.path.join(stub_dir, "gh-out")
    open(out_path, "w", encoding="utf-8").close()
    docker_path = os.path.join(stub_dir, "docker")
    with open(docker_path, "w", encoding="utf-8") as f:
        f.write(FAKE_DOCKER)
    os.chmod(docker_path, os.stat(docker_path).st_mode | stat.S_IXUSR)
    try:
        env = {
            "PATH": stub_dir + ":" + os.environ.get("PATH", ""),
            "HOME": repo_dir,
            "RUNNER_OS": "Linux",
            "GITHUB_EVENT_NAME": event_name,
            "GITHUB_OUTPUT": out_path,
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": "/dev/null",
            "FAKE_DOCKER_PULLED": os.path.join(stub_dir, "pulled"),
            "FAKE_DOCKER_DIGEST": "" if digest is None else digest,
        }
        for k, v in (step.get("env") or {}).items():
            ev = eval_value(v, ctx)
            env[str(k)] = "" if ev is None else str(ev)
        script = interpolate(step.get("run") or "", ctx)
        r = subprocess.run(
            ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", script],
            cwd=repo_dir, env=env, capture_output=True, text=True,
        )
        if r.returncode != 0:
            raise RuntimeError(
                f"step {step.get('id') or step.get('name')!r} exited {r.returncode}: "
                f"{(r.stderr or r.stdout).strip()}"
            )
        return outputs(out_path)
    finally:
        shutil.rmtree(stub_dir)


def gh_calls(path):
    """The calls that the stand-in gh recorded in PATH, in order."""
    with open(path, encoding="utf-8") as f:
        return [json.loads(line) for line in f if line.strip()]


def writes(calls):
    """The calls of CALLS that write: each whose method is not GET. A GraphQL query (gh api graphql) reads, though gh
    sends it as a POST."""
    return [c for c in calls if c["endpoint"] != "graphql" and c["method"] != "GET"]


def needs_of(job):
    """The jobs that JOB needs, as a list."""
    needs = job.get("needs") or []
    return [needs] if isinstance(needs, str) else list(needs)


def condition_holds(cond, ctx):
    """A job's or a step's `if:` COND as GitHub reads it: one that names no status function is success() && (COND)."""
    named = isinstance(cond, str) and STATUS_FUNCTION_RE.search(cond)
    return bool(named or ctx.get("success", True)) and eval_if(cond, ctx)


def job_order(wf, jobs, given):
    """The jobs JOBS of WF that GIVEN does not hold, each after the jobs it needs and otherwise in the file's order. A
    job of GIVEN counts as done. When JOBS holds safe_outputs, each job of JOBS that no `needs` orders before it (one
    that safe_outputs needs neither itself nor through another job) runs after it (k2): GitHub can run such a job at
    the same time as safe_outputs, and the runner takes the order in which that job's label calls come last."""
    unknown = sorted(set(jobs) - set(wf.get("jobs") or {}))
    assert not unknown, f"the workflow has no jobs {unknown}"
    pending = [j for j in wf["jobs"] if j in jobs and j not in given]
    before, todo = set(), needs_of(wf["jobs"]["safe_outputs"]) if "safe_outputs" in pending else []
    while todo:
        need = todo.pop()
        if need not in before:
            before.add(need)
            todo += needs_of(wf["jobs"].get(need) or {})
    waits = {j: set(needs_of(wf["jobs"][j])) for j in pending}
    if "safe_outputs" in pending:
        for j in pending:
            if j != "safe_outputs" and j not in before:
                waits[j].add("safe_outputs")
    done, order = set(given), []
    while pending:
        ready = next((j for j in pending if waits[j] <= done), None)
        assert ready is not None, f"the jobs {pending} need a job that the case neither runs nor gives"
        order.append(ready)
        done.add(ready)
        pending.remove(ready)
    return order


# The id below the first that the stand-in gh gives a new check run when the case gives none higher, in the range of
# F12's ids.
CHECK_RUN_IDS = 149300000000


class CheckRuns:
    """The check runs that the stand-in gh keeps for the runs of one case (H0), in a file of their own: {"next_id",
    "check_runs"}, each check run with its id, name, head_sha and app.id and what a POST or a PATCH gave it. Each new
    check run gets the next id, above each id that the file holds, so that ids order check runs as GitHub's do."""

    def __init__(self, *runs):
        fd, self.path = tempfile.mkstemp(prefix="test-ci-checks-", suffix=".json")
        os.close(fd)
        self._write({"next_id": max([CHECK_RUN_IDS] + [r["id"] for r in runs]) + 1,
                     "check_runs": [dict(r) for r in runs]})

    def _read(self):
        with open(self.path, encoding="utf-8") as f:
            return json.load(f)

    def _write(self, store):
        with open(self.path, "w", encoding="utf-8") as f:
            json.dump(store, f)

    def add(self, **run):
        """Add the check run RUN with the next id, as GitHub shows one that no job of the case makes; return its id."""
        store = self._read()
        store["check_runs"].append(dict(run, id=store["next_id"]))
        store["next_id"] += 1
        self._write(store)
        return store["next_id"] - 1

    def all(self):
        """Each check run, in the order of the file."""
        return self._read()["check_runs"]

    def close(self):
        os.remove(self.path)


class JobRunner:
    """H0, the job runner, for one run of the workflow WF on the event that CTX describes: it runs the jobs JOBS (when
    None, each job of WF that GIVEN does not hold), each after the jobs it needs, as GitHub runs them. CTX holds the
    contexts that evaluate looks up (github.*, inputs.*, secrets.*). run_jobs runs each job to its end; a case of two
    review runs of one head runs the jobs of each run step by step instead (advance, cancel, interleave).

    GIVEN maps each job that the case stands in for, one the runner does not run (gh-aw's agent, say), to its
    {"result": ..., "outputs": {...}}. A job runs when its `if:` holds against CTX with needs.<job>.result and
    needs.<job>.outputs.* of each job it needs, success() true when each of those succeeded and failure() true when one
    failed; else it is skipped. STAND_INS maps each job of JOBS whose `if:` the runner evaluates so but whose steps it
    does not run (gh-aw's own jobs, say) to the {"result": ..., "outputs": {...}} that it ends with when its `if:`
    holds. In a job that runs, a step runs when its `if:` holds against the same context with env.* of the workflow and
    the job, steps.<id>.outputs.* and steps.<id>.outcome of the steps before it, runner.temp, and success() true while
    no step before it failed. A `run:` step runs in the job's own working directory under `bash --noprofile --norc -eo
    pipefail`, with GitHub's variables that CTX gives (RUNNER_VARIABLES), the env of the workflow, the job and the step
    filled in by the evaluator, files of its own for GITHUB_OUTPUT and GITHUB_STEP_SUMMARY, and the stand-in gh first on
    PATH. The job's `outputs:`, filled in, feed the jobs after it. Each job's job-level concurrency is evaluated with
    the same context as its `if:` (job_concurrency).

    API maps each endpoint to the stand-in gh's answer, which it gets as JSON, to Answers, the answers of its successive
    calls, to GH_FAIL, which makes the call fail, or to GhFails, which fails it with a text on stderr; the list of a
    workflow's runs goes under its endpoint without a query, and the stand-in gh answers each read of it with the runs
    that match the read's query. AGENT_OUTPUT maps each name of AGENT_OUTPUT_FILES to the text that gh-aw's download of
    the agent's output puts in place. LABELS maps the number of each item whose labels the stand-in gh keeps to the
    names of its labels when the run starts. CHECKS, when given, is the CheckRuns that the stand-in gh keeps, which the
    runs of a case share. Where safe_outputs ends as a stand-in, its `if:` holding, the runner applies the label items
    of the validated output at its place in the order, as gh-aw does (_apply_label_items)."""

    def __init__(self, wf, ctx, jobs=None, given=None, api=None, agent_output=None, stand_ins=None, labels=None,
                 checks=None):
        given = given or {}
        self.wf, self.ctx, self.agent_output, self.stand_ins = wf, ctx, agent_output, stand_ins or {}
        self.labels, self.checks = labels or {}, checks
        self.order = job_order(wf, list(wf.get("jobs") or {}) if jobs is None else jobs, given)
        # The steps of each job that has started and not ended, with the id of the step that it runs next, and the
        # job-level concurrency of each job that has started.
        self.started, self.groups = {}, {}
        self.run = {"jobs": {j: {"result": g["result"], "outputs": dict(g.get("outputs") or {})}
                             for j, g in given.items()}, "calls": [], "app_tokens": [], "artifacts": []}
        self.tmp = tempfile.mkdtemp(prefix="test-ci-jobs-")
        self.bindir, self.api_dir, self.labels_dir = (os.path.join(self.tmp, d) for d in ("bin", "api", "labels"))
        for d in (self.bindir, self.api_dir, self.labels_dir):
            os.makedirs(d)
        gh_path = os.path.join(self.bindir, "gh")
        with open(gh_path, "w", encoding="utf-8") as f:
            f.write(STAND_IN_GH)
        os.chmod(gh_path, os.stat(gh_path).st_mode | stat.S_IXUSR)
        for endpoint, answer in (api or {}).items():
            key = os.path.join(self.api_dir, hashlib.sha256(endpoint.encode()).hexdigest())
            if answer is GH_FAIL or isinstance(answer, GhFails):
                with open(key + ".fail", "w", encoding="utf-8") as f:
                    f.write(answer if isinstance(answer, GhFails) else "")
                continue
            files = [(f"{n}.json", a) for n, a in enumerate(answer, 1)] if isinstance(answer, Answers) else [
                ("json", answer)]
            for suffix, each in files:
                with open(f"{key}.{suffix}", "w", encoding="utf-8") as f:
                    json.dump(each, f)
        for number, names in self.labels.items():
            with open(os.path.join(self.labels_dir, f"{number}.json"), "w", encoding="utf-8") as f:
                json.dump(list(names), f)

    def context(self, jid):
        """The context of the job JID, whose needs have ended: CTX with needs.<job>.result and needs.<job>.outputs.* of
        each job that it needs, and success(), failure() and cancelled() as GitHub gives them to the job's `if:`."""
        jctx, results = dict(self.ctx), []
        for need in needs_of(self.wf["jobs"][jid]):
            done = self.run["jobs"][need]
            results.append(done["result"])
            jctx[f"needs.{need}.result"] = done["result"]
            jctx.update({f"needs.{need}.outputs.{k}": v for k, v in done["outputs"].items()})
        jctx.update(success=all(r == "success" for r in results), failure="failure" in results, cancelled=False)
        return jctx

    def concurrency(self, jid):
        """The job-level concurrency of the job JID, whose needs have ended (job_concurrency)."""
        return job_concurrency(self.wf["jobs"][jid], self.context(jid))

    def ended(self, jid):
        """Whether the job JID has ended, or the case gives it."""
        return jid in self.run["jobs"]

    def advance(self, through=None, until=None):
        """Run the jobs through the job THROUGH (None: each job), THROUGH itself up to its step whose id is UNTIL,
        which does not run yet (None: to its end). A job that has ended stays as it ended."""
        assert until is None or any(st.get("id") == until for st in self.wf["jobs"][through].get("steps") or []), \
            f"the job {through} has no step with the id {until}"
        for jid in self.order:
            if not self.ended(jid):
                if jid not in self.started:
                    self._start(jid)
                if jid in self.started and not self._drive(jid, until if jid == through else None):
                    return
            if jid == through:
                return

    def cancel(self, jid):
        """End the job JID, which has started and not ended, as GitHub cancels a job: before the step it runs next."""
        try:
            self.started[jid][0].send(CANCEL)
        except StopIteration as stop:
            self._end(jid, stop.value)
        assert self.ended(jid), f"the job {jid} ran on after its cancel"

    def cancel_pending(self, jid):
        """End a job replaced in a concurrency queue without starting its steps or publishing its outputs."""
        assert jid not in self.started and not self.ended(jid), f"the job {jid} is not pending"
        self.groups[jid] = self.concurrency(jid)
        self._end(jid, {"result": "cancelled", "outputs": {}, "steps": [], "calls": []})

    def finish(self):
        """The run, once no job has started and not ended: {"jobs": {id: {"result", "outputs", "steps", "calls",
        "concurrency"}}, "calls", "app_tokens", "artifacts", "labels"}, and "checks" with CHECKS: each job of GIVEN and
        each job that ended, with the steps and gh calls of each job that ran and the job-level concurrency of each job
        that started; every gh call, in the order in which the jobs ended; the `with:` of each app token step; each
        artifact uploaded, as {"name", "files"}, with each file's bytes; the labels of each item of LABELS; and each
        check run of CHECKS."""
        assert not self.started, f"the jobs {sorted(self.started)} have started and not ended"
        self.run["labels"] = {}
        for number in self.labels:
            with open(os.path.join(self.labels_dir, f"{number}.json"), encoding="utf-8") as f:
                self.run["labels"][number] = json.load(f)
        if self.checks is not None:
            self.run["checks"] = self.checks.all()
        return self.run

    def close(self):
        shutil.rmtree(self.tmp)

    def _start(self, jid):
        """Start the job JID: skipped when its `if:` does not hold, ended as its stand-in when it has one, else at its
        first step (_job_steps)."""
        job, jctx = self.wf["jobs"][jid], self.context(jid)
        self.groups[jid] = job_concurrency(job, jctx)
        if not condition_holds(job.get("if"), jctx):
            self._end(jid, {"result": "skipped", "outputs": {}, "steps": [], "calls": []})
        elif jid in self.stand_ins:
            given = self.stand_ins[jid]
            self._end(jid, {"result": given["result"], "outputs": dict(given.get("outputs") or {}), "steps": [],
                            "calls": []})
            if jid == "safe_outputs":
                _apply_label_items(self.agent_output, jctx, self.labels_dir)
        else:
            steps = _job_steps(self, job, jid, jctx, os.path.join(self.tmp, "jobs", jid))
            try:
                self.started[jid] = [steps, next(steps)]
            except StopIteration as stop:
                self._end(jid, stop.value)

    def _drive(self, jid, until):
        """Run the steps of the job JID, which has started, up to its step UNTIL or to its end; return whether it
        ended."""
        entry = self.started[jid]
        try:
            while until is None or entry[1] != until:
                entry[1] = entry[0].send(None)
        except StopIteration as stop:
            self._end(jid, stop.value)
            return True
        return False

    def _end(self, jid, ran):
        self.started.pop(jid, None)
        self.run["jobs"][jid] = dict(ran, concurrency=self.groups[jid])
        self.run["calls"] += ran["calls"]


def run_to_end(runner):
    """Run each job of RUNNER (JobRunner) to its end, and return the run (its finish)."""
    try:
        runner.advance()
        return runner.finish()
    finally:
        runner.close()


def run_jobs(wf, ctx, jobs=None, given=None, api=None, agent_output=None, stand_ins=None, labels=None, checks=None):
    """Run the jobs JOBS of the workflow WF with the job runner, each to its end, and return the run (JobRunner and its
    finish)."""
    return run_to_end(JobRunner(wf, ctx, jobs, given, api, agent_output, stand_ins, labels, checks))


def job_concurrency(job, ctx):
    """The concurrency of JOB, a job or a workflow, as GitHub evaluates it with CTX, the context of the job's `if:`, in
    which only the outputs of the jobs that JOB needs are found: {"group", "cancel-in-progress", "queue"}, or None when
    it has none."""
    concurrency = job.get("concurrency")
    if concurrency is None:
        return None
    if isinstance(concurrency, str):
        return {"group": interpolate(concurrency, ctx), "cancel-in-progress": False, "queue": "single"}
    return {"group": interpolate(str(concurrency.get("group") or ""), ctx),
            "cancel-in-progress": truthy(eval_value(concurrency.get("cancel-in-progress"), ctx)),
            "queue": eval_value(concurrency.get("queue", "single"), ctx)}


def interleave(runners, moves):
    """Make MOVES on RUNNERS sharing check runs. A move (runner, job, until) advances through JOB to its step UNTIL
    (None: its end); CANCEL ends the job before its next step, and a callable injects an outside event. A busy job
    group defers the move and later moves of that run. queue max retains every pending job; the default single queue
    cancels the previous pending job on replacement. Releasing a group admits the pending jobs in arrival order.
    cancel-in-progress cancels the holder instead. Runs under way must have distinct run-level groups."""
    queue, pending = list(moves), []

    def run_group(runner):
        return (job_concurrency(runner.wf, runner.ctx) or {}).get("group")

    def under_way(runner):
        done = [runner.ended(j) for j in runner.order]
        return bool(runner.started) or any(done) and not all(done)

    def holders(group):
        return [(r, j) for r in runners for j in r.started
                if r.groups[j] and r.groups[j]["group"] == group]

    def free(runner, jid, move):
        if not condition_holds(runner.wf["jobs"][jid].get("if"), runner.context(jid)):
            return True
        group = run_group(runner)
        same = [group for other in runners if group is not None and other is not runner and under_way(other)
                and run_group(other) == group]
        assert not same, f"a run under way shares the run-level group {same}, so GitHub would run one after the other"
        mine = runner.concurrency(jid)
        if not mine:
            return True
        held = holders(mine["group"])
        if not held:
            return True
        if mine["cancel-in-progress"]:
            for other, job in held:
                other.cancel(job)
                queue[:] = [m for m in queue if callable(m) or (m[0], m[1]) != (other, job)]
            return True
        if mine["queue"] != "max":
            for waiting in list(pending):
                if waiting["group"] == mine["group"]:
                    pending.remove(waiting)
                    waiting["runner"].cancel_pending(waiting["job"])
                    queue[:0] = waiting["moves"]
        pending.append({"runner": runner, "job": jid, "group": mine["group"], "moves": [move]})
        return False

    def make(move):
        if callable(move):
            move()
            return
        runner, jid, until = move
        if runner.ended(jid):
            return
        waiting = next((p for p in pending if p["runner"] is runner), None)
        if until == CANCEL:
            if waiting is not None and waiting["job"] == jid:
                pending.remove(waiting)
                runner.cancel_pending(jid)
                queue[:0] = waiting["moves"]
            else:
                runner.cancel(jid)
            return
        if waiting is not None:
            waiting["moves"].append(move)
            return
        for job in runner.order[:runner.order.index(jid) + 1]:
            if not runner.ended(job):
                if job not in runner.started and not free(runner, job, move):
                    return
                runner.advance(job, until if job == jid else None)
                if job in runner.started:
                    return

    while queue:
        make(queue.pop(0))
        while True:
            ready = next((p for p in pending if not holders(p["group"])), None)
            if ready is None:
                break
            pending.remove(ready)
            for move in ready["moves"]:
                make(move)
    assert not pending, f"the case leaves pending jobs {[p['job'] for p in pending]}"


def _apply_label_items(agent_output, ctx, labels_dir):
    """gh-aw's safe_outputs job, as the job runner stands in for it with the context CTX: each add_labels and
    remove_labels item of the validated output of AGENT_OUTPUT, in its order, on the labels in LABELS_DIR of the item
    that it names (its item_number, else the item of the event), when detection accepted the agent's output. gh-aw
    applies no item after a threat: its handler manager aborts add_labels and remove_labels when detection concluded
    warning, and refuses each item when it concluded failure (actions/setup/js/safe_output_handler_manager.cjs:283-296
    and 1730-1748 at v1.4.8), and either conclusion gives detection_success false. It takes off a label that the item
    does not carry without a word (remove_labels.cjs:222-223)."""
    if agent_output is None or ctx.get("needs.detection.outputs.detection_success") != "true":
        return
    event_item = ctx.get("github.event.issue.number") or ctx.get("github.event.pull_request.number")
    for item in json.loads(agent_output[AGENT_OUTPUT_FILES[1]]).get("items") or []:
        if item.get("type") not in ("add_labels", "remove_labels"):
            continue
        number = item.get("item_number") or event_item
        path = os.path.join(labels_dir, f"{number}.json")
        assert os.path.isfile(path), f"the case gives no labels of item {number}, which a {item['type']} item names"
        with open(path, encoding="utf-8") as f:
            names = json.load(f)
        named = [label if isinstance(label, str) else label.get("name") for label in item.get("labels") or []]
        if item["type"] == "add_labels":
            names += [n for n in dict.fromkeys(named) if n not in names]
        else:
            names = [n for n in names if n not in named]
        with open(path, "w", encoding="utf-8") as f:
            json.dump(names, f)


def _job_steps(runner, job, jid, ctx, jobdir):
    """The steps of JOB, the job JID of the run of RUNNER (JobRunner), run in JOBDIR with the context CTX: a generator
    that yields the id of each step before it runs that step, ends the job as cancelled when it is sent CANCEL there,
    and returns the job's result, outputs, steps and gh calls."""
    for st in job.get("steps") or []:
        uses = str(st.get("uses") or "")
        action = uses.split("@", 1)[0]
        known = action in (APP_TOKEN_ACTION, UPLOAD_ACTION) or (
            action == DOWNLOAD_ACTION and (st.get("with") or {}).get("pattern") == AGENT_OUTPUT_PATTERN)
        assert not uses or known, f"job {jid}: the runner has no stand-in for the step {st.get('name') or uses!r}"
    workdir, home, temp = (os.path.join(jobdir, d) for d in ("work", "home", "temp"))
    for d in (workdir, home, temp):
        os.makedirs(d)
    calls_path = os.path.join(jobdir, "gh-calls.jsonl")
    open(calls_path, "w").close()
    ctx = dict(ctx, **{"runner.temp": temp, "runner.os": "Linux"})
    env = {
        "PATH": runner.bindir + ":" + os.environ.get("PATH", ""),
        "HOME": home,
        "TMPDIR": temp,
        "RUNNER_TEMP": temp,
        "RUNNER_OS": "Linux",
        "GITHUB_WORKSPACE": workdir,
        "GITHUB_SERVER_URL": "https://github.com",
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": "/dev/null",
        "STAND_IN_GH_API": runner.api_dir,
        "STAND_IN_GH_CALLS": calls_path,
        "STAND_IN_GH_LABELS": runner.labels_dir,
        "STAND_IN_GH_CHECKS": runner.checks.path if runner.checks is not None else "",
        "STAND_IN_GH_TOKEN_APPS": json.dumps(TOKEN_APPS),
    }
    env.update({var: as_text(ctx[key]) for var, key in RUNNER_VARIABLES if key in ctx})
    for scope in (runner.wf.get("env"), job.get("env")):
        for k, v in (scope or {}).items():
            env[str(k)] = ctx[f"env.{k}"] = as_text(eval_value(v, ctx))
    steps, failed, cancelled = [], False, False
    for n, st in enumerate(job.get("steps") or []):
        if (yield st.get("id")) == CANCEL:
            cancelled = True
            break
        ctx.update(success=not failed, failure=failed)
        step = {"id": st.get("id"), "name": st.get("name") or st.get("uses") or "run", "uses": st.get("uses"),
                "outcome": "skipped", "exit": None, "stdout": "", "stderr": "", "summary": "", "outputs": {}}
        steps.append(step)
        if condition_holds(st.get("if"), ctx):
            if "run" in st:
                paths = [os.path.join(temp, f"{name}-{n}") for name in ("output", "summary", "env")]
                for path in paths:
                    open(path, "w").close()
                out_path, summary_path, env_path = paths
                step_env = dict(env, GITHUB_OUTPUT=out_path, GITHUB_STEP_SUMMARY=summary_path, GITHUB_ENV=env_path)
                step_env.update({str(k): as_text(eval_value(v, ctx)) for k, v in (st.get("env") or {}).items()})
                r = subprocess.run(
                    ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", interpolate(st["run"], ctx)],
                    cwd=workdir, env=step_env, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120,
                )
                with open(summary_path, encoding="utf-8") as f:
                    step.update(exit=r.returncode, stdout=r.stdout, stderr=r.stderr, summary=f.read(),
                                outputs=outputs(out_path))
                # What the step wrote to GITHUB_ENV is in the env of each step after it, as env.* too.
                for k, v in outputs(env_path).items():
                    env[k] = ctx[f"env.{k}"] = v
                ok = r.returncode == 0
            else:
                ok = _stand_in_action(st, ctx, workdir, runner.agent_output, runner.run, step)
            step["outcome"] = "success" if ok else "failure"
            failed = failed or not (ok or truthy(eval_value(st.get("continue-on-error"), ctx)))
        if step["id"]:
            ctx[f"steps.{step['id']}.outcome"] = step["outcome"]
            ctx.update({f"steps.{step['id']}.outputs.{k}": v for k, v in step["outputs"].items()})
    job_outputs = {str(k): interpolate(str(v), ctx) for k, v in (job.get("outputs") or {}).items()}
    return {"result": "cancelled" if cancelled else "failure" if failed else "success", "outputs": job_outputs,
            "steps": steps, "calls": gh_calls(calls_path)}


def _stand_in_action(st, ctx, workdir, agent_output, run, step):
    """Run the stand-in of the `uses:` step ST in WORKDIR for _job_steps; return whether it succeeded."""
    action = str(st["uses"]).split("@", 1)[0]
    given = {str(k): eval_value(v, ctx) for k, v in (st.get("with") or {}).items()}
    if action == APP_TOKEN_ACTION:
        run["app_tokens"].append(given)
        step["outputs"] = {"token": APP_TOKEN}
        return True
    if action == UPLOAD_ACTION:
        files = {}
        for line in as_text(given.get("path")).splitlines():
            if not line.strip():
                continue
            path = os.path.join(workdir, line.strip())
            if os.path.isfile(path):
                with open(path, "rb") as f:
                    files[os.path.basename(path)] = f.read()
                continue
            for root, _dirs, names in os.walk(path):
                for name in names:
                    with open(os.path.join(root, name), "rb") as f:
                        files[os.path.relpath(os.path.join(root, name), path)] = f.read()
        if files:
            run["artifacts"].append({"name": as_text(given.get("name")), "files": files})
        return bool(files) or as_text(given.get("if-no-files-found")) != "error"
    # gh-aw's download of the agent's output: the case's two files, which the artifacts agent and agent-output-fallback
    # each hold. download-artifact merges them into its path with merge-multiple true, and else puts each artifact in a
    # directory of its own name there.
    if agent_output is None:
        step["stderr"] = "the case gives no agent output to download"
        return False
    dest = os.path.join(workdir, as_text(given.get("path")))
    jobdir = os.path.dirname(workdir)
    assert os.path.commonpath([jobdir, os.path.abspath(dest)]) == jobdir, f"the download's path {dest} leaves the job"
    merged = as_text(given.get("merge-multiple")) == "true"
    for where in [dest] if merged else [os.path.join(dest, "agent"), os.path.join(dest, "agent-output-fallback")]:
        os.makedirs(where, exist_ok=True)
        for name in AGENT_OUTPUT_FILES:
            with open(os.path.join(where, name), "w", encoding="utf-8") as f:
                f.write(agent_output[name])
    return True


def _step_compiles_rocq(step, action):
    """True if STEP compiles Rocq directly or invokes an action that does."""
    uses = str(step.get("uses") or "")
    for prefix in COMPILE_USES_PREFIXES:
        if uses == prefix or uses.startswith(prefix + "@"):
            return True
    run = step.get("run")
    if isinstance(run, str) and COMPILE_RUN_RE.search(run):
        return True
    if uses.startswith("./"):
        local_act = load_local_action(uses, action)
        if local_act:
            for astep in (local_act.get("runs") or {}).get("steps") or []:
                if _step_compiles_rocq(astep, None):
                    return True
    return False


def _job_uses_composite(job):
    return any(str(step.get("uses") or "").startswith("./.github/actions/") for step in job.get("steps") or [])


def _job_has_save_step(job, action):
    for step in job.get("steps") or []:
        uses = str(step.get("uses") or "")
        if _cache_step_kind(uses) in ("save", "both"):
            return True
        if uses.startswith("./"):
            local_act = load_local_action(uses, action)
            if local_act is None:
                return True
            for astep in (local_act.get("runs") or {}).get("steps") or []:
                if _cache_step_kind(str(astep.get("uses") or "")) in ("save", "both"):
                    return True
    return False


def _job_may_save(job, action):
    """True if JOB calls a local composite action or holds a cache save step: a job whose saves C1 accounts for."""
    return _job_uses_composite(job) or _job_has_save_step(job, action)


def _cache_step_kind(uses):
    if uses.startswith("actions/cache/restore@"):
        return "restore"
    if uses.startswith("actions/cache/save@"):
        return "save"
    if re.match(r"^actions/cache@", uses):
        return "both"
    return None


def _referenced_step_ids(text):
    return set(re.findall(r"steps\.([A-Za-z0-9_-]+)\.outputs\.", str(text or "")))


def _lane_ctx(event_ctx):
    """EVENT_CTX with what each step of a lane sees as well: a Linux runner, and no step failed or cancelled so far."""
    return dict(event_ctx, **{"runner.os": "Linux", "success": True, "cancelled": False, "failure": False})


def _cache_feeder_ids(steps):
    """The ids of the steps of STEPS whose outputs a cache step of STEPS reads in its key, restore-keys, path or if."""
    ids = set()
    for st in steps:
        if _cache_step_kind(str(st.get("uses") or "")):
            w = st.get("with") or {}
            for text in (w.get("key"), w.get("restore-keys"), w.get("path"), st.get("if")):
                ids |= _referenced_step_ids(text)
    return ids


def evaluate_job_caches(job, action, event_ctx, repo_dir, digest=DIGEST_A):
    """Evaluate the cache restore/save steps of JOB, and of each local composite action it calls, for each matrix
    entry. One walk serves the job's steps and the composite's: it runs each step whose outputs a cache step of the
    same steps reads, and evaluates each cache step.

    Returns a list of dicts:
        {"matrix": entry, "restores": [...], "saves": [...], "outputs": {...}}
    where each restore/save dict holds the step's id, and its key, restore_keys (list[str]) and path as evaluated, and
    "outputs" maps the id of each step the walk ran to its outputs.
    """
    event_name = event_ctx["github.event_name"]

    def walk(steps, ctx, restores, saves, outputs):
        needed_ids = _cache_feeder_ids(steps)
        for st in steps:
            if not eval_if(st.get("if"), ctx):
                continue
            sid = st.get("id")
            uses = str(st.get("uses") or "")
            if sid in needed_ids and isinstance(st.get("run"), str):
                outputs[sid] = run_step_for_outputs(st, ctx, repo_dir, event_name, digest=digest)
                for k, v in outputs[sid].items():
                    ctx[f"steps.{sid}.outputs.{k}"] = v
            kind = _cache_step_kind(uses)
            if kind:
                w = st.get("with") or {}
                rk_raw = str(eval_value(w.get("restore-keys") or "", ctx))
                rec = {
                    "id": sid,
                    "key": str(eval_value(w.get("key") or "", ctx)),
                    "restore_keys": [line.strip() for line in rk_raw.splitlines() if line.strip()],
                    "path": str(eval_value(w.get("path") or "", ctx)),
                }
                if kind in ("restore", "both"):
                    restores.append(rec)
                if kind in ("save", "both"):
                    saves.append(rec)
                if sid:
                    ctx[f"steps.{sid}.outputs.cache-hit"] = "false"
            elif uses.startswith("./"):
                local_act = load_local_action(uses, action)
                if local_act is None:
                    raise FileNotFoundError(f"missing composite action for {uses}")
                # The composite sees its inputs, not the job's matrix: the defaults of its action.yml, then the
                # caller's `with:`. An input is a string: GitHub writes a boolean as true or false, a null as empty.
                act_ctx = _lane_ctx(event_ctx)
                for iname, idef in (local_act.get("inputs") or {}).items():
                    has_default = isinstance(idef, dict) and "default" in idef
                    act_ctx[f"inputs.{iname}"] = str(idef["default"]) if has_default else ""
                for iname, ival in (st.get("with") or {}).items():
                    ev = eval_value(ival, ctx)
                    act_ctx[f"inputs.{iname}"] = (
                        str(ev).lower() if isinstance(ev, bool) else "" if ev is None else str(ev)
                    )
                walk((local_act.get("runs") or {}).get("steps") or [], act_ctx, restores, saves, outputs)

    results = []
    for entry in matrix_entries(job):
        ctx = _lane_ctx(event_ctx)
        for k, v in entry.items():
            ctx[f"matrix.{k}"] = v
        restores, saves, outputs = [], [], {}
        walk(job.get("steps") or [], ctx, restores, saves, outputs)
        results.append({"matrix": entry, "restores": restores, "saves": saves, "outputs": outputs})
    return results


def check_c0(report, workflows, action, repo_dir, trees):
    """C0: inventory of every job that compiles Rocq, and its git-tree dune cache restore."""
    found = []
    for fname, wf in workflows.items():
        for jid, job in (wf.get("jobs") or {}).items():
            if not isinstance(job, dict):
                continue
            steps = job.get("steps") or []
            if any(_step_compiles_rocq(st, action) for st in steps):
                found.append((fname, jid, job))

    found_names = [f"{fn}:{jid}" for fn, jid, _ in found]
    expected_desc = "ci.yml:build, rocq-dev.yml:<job>, opam-install.yml:<job> (no dune cache)"

    bad = []
    opam_named = []
    for fname, jid, job in found:
        if fname == "opam-install.yml":
            opam_named.append(f"{fname}:{jid}")
            continue
        # Pick an event on which this workflow triggers to evaluate its restore step.
        ev_ctx = None
        for _name, cand in C1_EVENTS:
            if workflow_starts(workflows[fname], cand) and eval_if(job.get("if"), cand):
                ev_ctx = cand
                break
        if ev_ctx is None:
            ev_ctx = dict(C1_EVENTS)["pr-repo"]  # a pull request from this repository, when no event starts it
        try:
            lanes = evaluate_job_caches(job, action, ev_ctx, repo_dir)
        except Exception as exc:
            bad.append(f"{fname}:{jid} ({exc})")
            continue
        if not lanes:
            bad.append(f"{fname}:{jid} (no matrix entries)")
            continue
        for lane in lanes:
            tree_restores = [
                r for r in lane["restores"]
                if any(r["key"].endswith(t) for t in trees)
            ]
            if not tree_restores:
                bad.append(f"{fname}:{jid} {lane['matrix']} has no restore key ending in a git tree")

    list_ok = True
    list_note = ""
    expected_wfs = {"ci.yml", "rocq-dev.yml", "opam-install.yml"}
    found_wfs = {fn for fn, _, _ in found}
    ci_jobs = [jid for fn, jid, _ in found if fn == "ci.yml"]
    if found_wfs != expected_wfs or ci_jobs != ["build"]:
        list_ok = False
        list_note = f"; expected workflows {sorted(expected_wfs)} with ci.yml:build"

    apart = f"; opam-install apart: {opam_named}" if opam_named else ""
    report(
        not bad and list_ok,
        f"C0     inventory found {found_names} (expected: {expected_desc}){apart}"
        + (f"; FAIL: {bad}" if bad else "")
        + list_note,
    )


def check_c1(report, workflows, action, repo_dir, trees):
    """C1: which jobs save a dune cache on each event, and under which prefix."""
    # Expected saves per (workflow, job_id) across C1_EVENTS: event_name -> required prefix suffix ("-pr-" or "-main-").
    # Unknown jobs with save steps are reported as FAIL.
    rocq_dev_jobs = []
    if "rocq-dev.yml" in workflows:
        rocq_dev_jobs = [
            jid for jid, job in (workflows["rocq-dev.yml"].get("jobs") or {}).items()
            if isinstance(job, dict) and _job_may_save(job, action)
        ]

    expected = {
        ("ci.yml", "build"): {"push-main": "-main-", "pr-repo": "-pr-"},
    }
    for jid in (rocq_dev_jobs or ["<missing>"]):
        expected[("rocq-dev.yml", jid)] = {
            "schedule": "-main-",
        }

    # Find every job across every workflow that uses the composite action or holds a cache save.
    savers = []
    for fname, wf in workflows.items():
        for jid, job in (wf.get("jobs") or {}).items():
            if not isinstance(job, dict):
                continue
            if _job_may_save(job, action):
                savers.append((fname, jid))

    # Report missing expected workflows/jobs.
    for (fname, jid), ev_map in expected.items():
        if fname not in workflows:
            report(False, f"C1     {fname}: workflow file is missing")
            continue
        if jid == "<missing>" or jid not in (workflows[fname].get("jobs") or {}):
            report(False, f"C1     {fname}: no job with composite action or cache save step")
            continue
        wf = workflows[fname]
        job = wf["jobs"][jid]
        for ev_label, ev_ctx in C1_EVENTS:
            want_kind = ev_map.get(ev_label)
            try:
                if not workflow_starts(wf, ev_ctx) or not eval_if(job.get("if"), ev_ctx):
                    saved_records = []
                else:
                    lanes = evaluate_job_caches(job, action, ev_ctx, repo_dir)
                    saved_records = []
                    for lane in lanes:
                        for sv in lane["saves"]:
                            k = sv["key"]
                            pref = k
                            for t in trees:
                                if k.endswith(t):
                                    pref = k[:-len(t)]
                                    break
                            saved_records.append((lane["matrix"], pref, sv["path"]))
                if want_kind is None:
                    ok = len(saved_records) == 0
                    got_desc = "none" if not saved_records else [p for _, p, _ in saved_records]
                    report(
                        ok,
                        f"C1     {fname}:{jid} on {ev_label:26} saves {got_desc} (wanted none)",
                    )
                else:
                    want_path = ".dune-cache-pr" if want_kind == "-pr-" else ".dune-cache"
                    want_suffix = f"{want_kind}{DIGEST_A}-"
                    ok = bool(saved_records) and all(
                        p.startswith("dune-") and p.endswith(want_suffix) and path == want_path
                        for _, p, path in saved_records
                    )
                    got_desc = [(p, path) for _, p, path in saved_records] if saved_records else "none"
                    report(
                        ok,
                        f"C1     {fname}:{jid} on {ev_label:26} saves {got_desc} (wanted *{want_kind}<digest>- at {want_path})",
                    )
            except Exception as exc:
                report(False, f"C1     {fname}:{jid} on {ev_label:26} error: {exc}")

    # Any other job in any workflow that saves a cache is unexpected and must fail naming the job, but
    # opam-install.yml's, whose one saved path C3 checks.
    unknown = [(fn, jid) for fn, jid in savers if (fn, jid) not in expected and fn != "opam-install.yml"]
    for fn, jid in unknown:
        report(False, f"C1     unexpected job with cache save step: {fn}:{jid}")
    if not unknown:
        report(True, "C1     no unexpected job holds an actions/cache/save step")

    # Explicit fork pull request check across every workflow and job.
    fork_ctx = dict(C1_EVENTS)[("pr-fork")]
    fork_savers = []
    for fn, jid in savers:
        wf = workflows[fn]
        job = wf["jobs"][jid]
        try:
            if workflow_starts(wf, fork_ctx) and eval_if(job.get("if"), fork_ctx):
                lanes = evaluate_job_caches(job, action, fork_ctx, repo_dir)
                for lane in lanes:
                    if lane["saves"]:
                        fork_savers.append(f"{fn}:{jid}")
                        break
        except Exception as exc:
            fork_savers.append(f"{fn}:{jid} (error: {exc})")
    report(
        not fork_savers,
        f"C1     fork pull_request saves nothing (saving: {fork_savers})",
    )


def check_c2(report, workflows, action, repo_dir, t1, t2):
    """C2: composite action keys, prefixes and paths, main's push save equal to a pull request's first restore, and
    fetch-depth: 2."""
    if action is None:
        report(False, f"C2     composite action missing: {ACTION_PATH}")
        return

    asteps = (action.get("runs") or {}).get("steps") or []
    by_id = {st.get("id"): st for st in asteps if isinstance(st, dict) and st.get("id")}
    keys_step = by_id.get("keys")
    rb_step = by_id.get("restore-base")
    rp_step = by_id.get("restore-pr")
    sv_step = by_id.get("save")

    # 1. Only the composite `keys` step may write literal `dune-` keys; no cache step anywhere
    #    in the composite or any workflow may hold a literal `dune-` in `key:`/`restore-keys:`,
    #    and `keys` must read inputs via `env:`, never `${{ }}` inside its script text.
    stray_literals = []
    for st in asteps:
        if not isinstance(st, dict):
            continue
        w = st.get("with") or {}
        for field in ("key", "restore-keys"):
            val = str(w.get(field) or "")
            if "dune-" in val or (val and "steps.keys.outputs." not in val and _cache_step_kind(str(st.get("uses") or ""))):
                stray_literals.append(f"action:{st.get('id') or st.get('name')}.{field}={val!r}")
    for fname, wf in workflows.items():
        for jid, job in (wf.get("jobs") or {}).items():
            if not isinstance(job, dict):
                continue
            jsteps = job.get("steps") or []
            cache_feeders = set()
            for st in jsteps:
                w = st.get("with") or {}
                for field in ("key", "restore-keys"):
                    val = str(w.get(field) or "")
                    if "dune-" in val:
                        stray_literals.append(f"{fname}:{jid}.{field}={val!r}")
                    if _cache_step_kind(str(st.get("uses") or "")):
                        cache_feeders |= _referenced_step_ids(val)
            for st in jsteps:
                if st.get("id") in cache_feeders and "dune-" in str(st.get("run") or ""):
                    stray_literals.append(f"{fname}:{jid}:{st.get('id')} computes literal dune- key outside composite")
    keys_has_expr_in_run = bool(keys_step and "${{" in str(keys_step.get("run") or ""))
    report(
        keys_step is not None and not stray_literals and not keys_has_expr_in_run,
        f"C2     only composite `keys` writes dune- keys (stray: {stray_literals}, "
        f"expr-in-keys-run: {keys_has_expr_in_run})",
    )

    if not all((keys_step, rb_step, rp_step, sv_step)):
        missing = [k for k, v in (("keys", keys_step), ("restore-base", rb_step),
                                  ("restore-pr", rp_step), ("save", sv_step)) if v is None]
        report(False, f"C2     composite missing required step ids: {missing}")
        return

    # The (rocq, dune) pairs of ci.yml `build`'s matrix.
    ci_wf = workflows.get("ci.yml")
    ci_build = ((ci_wf or {}).get("jobs") or {}).get("build")
    ci_pairs = matrix_rocq_dune(ci_build) if ci_build else []

    docker_step = next(
        (st for st in asteps if str(st.get("uses") or "").startswith("rocq-prover/docker-opam-action@")),
        None,
    )

    # 2. Run `keys` step for each (rocq, dune), event in (pull_request, push, schedule), save in (base, pr, none).
    for rocq, dune in ci_pairs:
        for ev_name, want_restore_tree in (("pull_request", t1), ("push", t2), ("schedule", t2)):
            for save_mode in ("base", "pr", "none"):
                ctx = {
                    "inputs.rocq": rocq,
                    "inputs.dune": dune,
                    "inputs.save": save_mode,
                    "inputs.restore-pr": "true",
                    "github.event_name": ev_name,
                    "runner.os": "Linux",
                    "success": True,
                }
                try:
                    outs = run_step_for_outputs(keys_step, ctx, repo_dir, ev_name, digest=DIGEST_A)
                    for k, v in outs.items():
                        ctx[f"steps.keys.outputs.{k}"] = v
                    img = outs.get("image", "")
                    bp = outs.get("base-prefix", "")
                    pp = outs.get("pr-prefix", "")
                    lp = outs.get("legacy-prefix", "")
                    rk = outs.get("restore-key", "")
                    pk = outs.get("pr-key", "")
                    sk = outs.get("save-key", "")

                    rb_key = str(eval_value((rb_step.get("with") or {}).get("key", ""), ctx))
                    rb_rks = [s.strip() for s in str(eval_value((rb_step.get("with") or {}).get("restore-keys", ""), ctx)).splitlines() if s.strip()]
                    rb_path = str(eval_value((rb_step.get("with") or {}).get("path", ""), ctx))

                    rp_key = str(eval_value((rp_step.get("with") or {}).get("key", ""), ctx))
                    rp_rks = [s.strip() for s in str(eval_value((rp_step.get("with") or {}).get("restore-keys", ""), ctx)).splitlines() if s.strip()]
                    rp_path = str(eval_value((rp_step.get("with") or {}).get("path", ""), ctx))

                    sv_key = str(eval_value((sv_step.get("with") or {}).get("key", ""), ctx))
                    sv_path = str(eval_value((sv_step.get("with") or {}).get("path", ""), ctx))
                    sv_runs = eval_if(sv_step.get("if"), ctx)

                    problems = []
                    want_img = f"rocq/rocq-prover@sha256:{DIGEST_A}"
                    if img != want_img:
                        problems.append(f"image output {img!r} != {want_img!r}")
                    if docker_step is None:
                        problems.append("missing rocq-prover/docker-opam-action step")
                    else:
                        dw = docker_step.get("with") or {}
                        cimg = str(eval_value(dw.get("custom_image", ""), ctx))
                        if cimg != want_img:
                            problems.append(f"docker-opam-action custom_image {cimg!r} != {want_img!r}")
                        if "coq_version" in dw:
                            problems.append("docker-opam-action still sets coq_version alongside custom_image")
                    # Only a push names the legacy key (rows `legacy key` below).
                    prefixes = (bp, pp, lp) if ev_name == "push" else (bp, pp)
                    if not all(p.startswith("dune-") for p in prefixes):
                        problems.append(f"prefixes must start with dune-: {prefixes}")
                    if not all(rocq in p and dune in p for p in prefixes):
                        problems.append(f"prefixes must name rocq={rocq} and dune={dune}: {prefixes}")
                    if not bp.endswith(f"-main-{DIGEST_A}-"):
                        problems.append(f"base-prefix must end with -main-<digest>-: {bp!r}")
                    if not pp.endswith(f"-pr-{DIGEST_A}-"):
                        problems.append(f"pr-prefix must end with -pr-<digest>-: {pp!r}")
                    if DIGEST_A in lp:
                        problems.append(f"legacy-prefix must not contain digest: {lp!r}")
                    for a, b in itertools.permutations(prefixes, 2):
                        if a and b and a.startswith(b):
                            problems.append(f"prefix overlap: {b!r} prefixes {a!r}")
                    if rk != bp + want_restore_tree:
                        problems.append(f"restore-key {rk!r} != {bp + want_restore_tree!r}")
                    if rb_key != rk:
                        problems.append(f"restore-base key {rb_key!r} != restore-key {rk!r}")
                    want_rb_rks = [bp, lp] if ev_name == "push" else [bp]
                    if rb_rks != want_rb_rks:
                        problems.append(f"restore-base restore-keys {rb_rks!r} != {want_rb_rks!r}")
                    if pk != pp + t2:
                        problems.append(f"pr-key {pk!r} != {pp + t2!r}")
                    if rp_key != pk or not rp_key.startswith(pp):
                        problems.append(f"restore-pr key {rp_key!r} != pr-key {pk!r}")
                    if not rp_rks or not all(x.startswith(pp) for x in rp_rks):
                        problems.append(f"restore-pr restore-keys {rp_rks!r} do not start with {pp!r}")
                    if not eval_if(rp_step.get("if"), dict(ctx, **{"inputs.restore-pr": "true"})):
                        problems.append("restore-pr if is false when inputs.restore-pr == 'true'")
                    if eval_if(rp_step.get("if"), dict(ctx, **{"inputs.restore-pr": "false"})):
                        problems.append("restore-pr if is true when inputs.restore-pr == 'false'")
                    if save_mode == "base":
                        if not sv_runs:
                            problems.append("save step did not run for save=base")
                        if sk != bp + t2 or sv_key != sk:
                            problems.append(f"save=base key mismatch: sk={sk!r}, sv_key={sv_key!r}")
                        if sv_path != rb_path:
                            problems.append(f"save=base path {sv_path!r} != restore-base path {rb_path!r}")
                    elif save_mode == "pr":
                        if not sv_runs:
                            problems.append("save step did not run for save=pr")
                        if sk != pp + t2 or sv_key != sk:
                            problems.append(f"save=pr key mismatch: sk={sk!r}, sv_key={sv_key!r}")
                        if sv_path != rp_path:
                            problems.append(f"save=pr path {sv_path!r} != restore-pr path {rp_path!r}")
                    else:
                        if sv_runs:
                            problems.append("save step ran for save=none")
                        if sk != "":
                            problems.append(f"save=none output not empty: sk={sk!r}")
                    report(
                        not problems,
                        f"C2     keys rocq={rocq} dune={dune} ev={ev_name:12} save={save_mode:4}"
                        + ("" if not problems else f" FAIL: {problems}"),
                    )
                except Exception as exc:
                    report(False, f"C2     keys rocq={rocq} dune={dune} ev={ev_name:12} save={save_mode:4} error: {exc}")

    # 2b. Image digest in keys, on a push, where legacy-prefix is not empty: changing the image digest changes every
    #     v2 key and prefix (restore-base key/prefix, restore-pr key/prefix, save key for base and pr) and keeps
    #     legacy-prefix unchanged; missing digest fails `keys` with ::error::.
    if ci_pairs:
        rocq, dune = ci_pairs[0]
        digest_problems = []
        for save_mode in ("base", "pr"):
            base_ctx = {
                "inputs.rocq": rocq,
                "inputs.dune": dune,
                "inputs.save": save_mode,
                "inputs.restore-pr": "true",
                "github.event_name": "push",
                "runner.os": "Linux",
                "success": True,
            }
            try:
                outs_a = run_step_for_outputs(keys_step, base_ctx, repo_dir, "push", digest=DIGEST_A)
                outs_b = run_step_for_outputs(keys_step, base_ctx, repo_dir, "push", digest=DIGEST_B)
                for field in ("base-prefix", "pr-prefix", "restore-key", "pr-key", "save-key", "image"):
                    va, vb = outs_a.get(field, ""), outs_b.get(field, "")
                    if DIGEST_A not in va or DIGEST_B not in vb or va == vb:
                        digest_problems.append(f"save={save_mode} {field} did not track digest: A={va!r}, B={vb!r}")
                if outs_a.get("legacy-prefix") != outs_b.get("legacy-prefix"):
                    digest_problems.append(
                        f"legacy-prefix changed with digest: {outs_a.get('legacy-prefix')!r} vs {outs_b.get('legacy-prefix')!r}"
                    )
            except Exception as exc:
                digest_problems.append(f"save={save_mode} error: {exc}")
        report(
            not digest_problems,
            f"C2     image digest moves every v2 key and prefix (rocq={rocq} dune={dune})"
            + ("" if not digest_problems else f" FAIL: {digest_problems}"),
        )
        try:
            run_step_for_outputs(
                keys_step,
                {
                    "inputs.rocq": rocq,
                    "inputs.dune": dune,
                    "inputs.save": "base",
                    "inputs.restore-pr": "false",
                    "github.event_name": "push",
                    "runner.os": "Linux",
                    "success": True,
                },
                repo_dir,
                "push",
                digest="",
            )
            report(False, "C2     missing image digest must fail `keys` (exited 0)")
        except RuntimeError as exc:
            has_err = "::error::" in str(exc)
            report(
                has_err,
                f"C2     missing image digest fails `keys` with ::error:: ({exc})",
            )

    # 2c. The legacy key, on each lane of each caller of the composite (each entry of its matrix, or its one `with:`),
    #     on each event that starts the caller, with the inputs that the caller's `with:` sets. On a push
    #     `legacy-prefix` is the legacy prefix and restore one's last restore key, so that a lane with no `-main-`
    #     entry yet starts warm from main's `dune-build-` entries. On every other event, a pull request's or the daily
    #     schedule's, `legacy-prefix` is empty and restore one's restore keys, read as actions/cache reads them (one
    #     per line, trimmed, empty lines dropped), name no `dune-build-` key. Each restore resets an entry's last
    #     access, so a run that names the legacy key keeps an old entry from GitHub's eviction; and on a pull request
    #     an older entry of its own scope would win over main's exact key.
    for fname, wf in workflows.items():
        for jid, job in (wf.get("jobs") or {}).items():
            if not isinstance(job, dict):
                continue
            lane_step = next((st for st in job.get("steps") or [] if st.get("uses") == COMPOSITE_USES), None)
            if lane_step is None:
                continue
            lane_with = lane_step.get("with") or {}
            for ev_label, ev_ctx in C1_EVENTS:
                if not workflow_starts(wf, ev_ctx) or not eval_if(job.get("if"), ev_ctx):
                    continue
                ev_name = ev_ctx["github.event_name"]
                row = f"C2     legacy key {fname}:{jid} on {ev_name} ({ev_label})"
                try:
                    for lane in evaluate_job_caches(job, action, ev_ctx, repo_dir):
                        lctx = dict(_lane_ctx(ev_ctx), **{f"matrix.{k}": v for k, v in lane["matrix"].items()})
                        rocq, dune = (str(eval_value(lane_with.get(n), lctx)) for n in ("rocq", "dune"))
                        legacy = f"dune-build-Linux-rocq{rocq}-dune{dune}-"
                        lp = (lane["outputs"].get("keys") or {}).get("legacy-prefix")
                        rks = next((r["restore_keys"] for r in lane["restores"] if r["id"] == "restore-base"), None)
                        if ev_name == "push":
                            ok = lp == legacy and rks is not None and rks[-1:] == [legacy]
                            want = f"legacy-prefix={legacy!r}, and it as the last restore key"
                        else:
                            ok = lp == "" and rks is not None and not any(k.startswith("dune-build-") for k in rks)
                            want = "legacy-prefix='' and no dune-build- restore key"
                        report(
                            ok,
                            f"{row} rocq={rocq} dune={dune}: legacy-prefix={lp!r}, restore one's restore-keys"
                            f" {rks!r} (wanted {want})",
                        )
                except Exception as exc:
                    report(False, f"{row} error: {exc}")

    # 3. main's push run saves the key that a pull request's first restore names, each as ci.yml's `build` and the
    #    composite compute it. The scratch repository's first commit is A and its second B: the push of A is evaluated
    #    in a checkout of A, and the pull request's merge commit is B, whose HEAD^1 is A.
    if not ci_pairs:
        report(False, "C2     main's key: ci.yml build lists no (rocq, dune) lane")
    else:
        push_tmp = tempfile.mkdtemp(prefix="test-ci-push-")
        push_dir = os.path.join(push_tmp, "a")
        try:
            _git(repo_dir, "worktree", "add", "-q", "--detach", push_dir, "HEAD^1")
            push_lanes = evaluate_job_caches(ci_build, action, dict(C1_EVENTS)["push-main"], push_dir)
            pr_lanes = evaluate_job_caches(ci_build, action, dict(C1_EVENTS)["pr-repo"], repo_dir)

            def by_pair(lanes):
                return {(str(lane["matrix"].get("rocq", "")), str(lane["matrix"].get("dune", ""))): lane
                        for lane in lanes}

            push_by, pr_by = by_pair(push_lanes), by_pair(pr_lanes)
            for rocq, dune in ci_pairs:
                saves = (push_by.get((rocq, dune)) or {}).get("saves") or []
                restores = (pr_by.get((rocq, dune)) or {}).get("restores") or []
                push_key = saves[0]["key"] if saves else None
                first = restores[0] if restores else None
                pr_key = first["key"] if first else None
                report(
                    bool(push_key) and push_key == pr_key and push_key.endswith(t1),
                    f"C2     main's key rocq={rocq} dune={dune}: a push of A saves {push_key!r}, a pull request"
                    f" with HEAD^1 A restores first ({first and first['id']}) {pr_key!r}",
                )
        except Exception as exc:
            report(False, f"C2     main's key error: {exc}")
        finally:
            shutil.rmtree(push_tmp)
            _git(repo_dir, "worktree", "prune")

    # 4. ci.yml `build` checkout sets fetch-depth: 2.
    fetch_depth = None
    if ci_build:
        for st in ci_build.get("steps") or []:
            if str(st.get("uses") or "").startswith("actions/checkout@"):
                fetch_depth = (st.get("with") or {}).get("fetch-depth")
                break
    report(
        fetch_depth == 2,
        f"C2     ci.yml build checkout fetch-depth={fetch_depth!r} (wanted 2)",
    )


def _contains_dev_value(obj):
    if isinstance(obj, dict):
        return any(_contains_dev_value(v) for v in obj.values())
    if isinstance(obj, list):
        return any(_contains_dev_value(v) for v in obj)
    if isinstance(obj, str):
        return obj.strip() == "dev" or "rocq/rocq-prover:dev" in obj
    return False


def check_c3(report, workflows):
    """C3: R3 and R4 triggers, workflow isolation, and opam-install.yml contract."""
    ci = workflows.get("ci.yml")
    if ci is None:
        report(False, "C3     ci.yml missing")
    else:
        ci_on = normalize_on(ci)
        report(
            "workflow_dispatch" not in ci_on,
            f"C3     ci.yml has no workflow_dispatch (on: {sorted(ci_on)})",
        )
        dev_hits = []
        opam_hits = []
        for jid, job in (ci.get("jobs") or {}).items():
            if not isinstance(job, dict):
                continue
            jname = str(job.get("name") or "")
            if jname.strip().lower() == "opam install" or jid == "opam":
                opam_hits.append(f"job {jid!r} (name {jname!r})")
            if _contains_dev_value((job.get("strategy") or {}).get("matrix")):
                dev_hits.append(f"job {jid} matrix")
            if _contains_dev_value(job.get("container")):
                dev_hits.append(f"job {jid} container")
            for st in job.get("steps") or []:
                if _contains_dev_value(st.get("with")):
                    dev_hits.append(f"job {jid} step {st.get('name') or st.get('uses')} with")
                run = str(st.get("run") or "")
                if "rocq/rocq-prover:dev" in run:
                    dev_hits.append(f"job {jid} step run mentions rocq/rocq-prover:dev")
                if re.search(r"\bopam\s+pin\s+add\b", run):
                    opam_hits.append(f"job {jid} step {st.get('name')!r} runs opam pin add")
        report(not dev_hits, f"C3     ci.yml has no dev job or matrix entry (found: {dev_hits})")
        report(not opam_hits, f"C3     ci.yml has no opam install job (found: {opam_hits})")

    # Trigger checks for rocq-dev.yml and opam-install.yml.
    for fname in ("rocq-dev.yml", "opam-install.yml"):
        wf = workflows.get(fname)
        if wf is None:
            report(False, f"C3     {fname} is missing")
            continue
        on = normalize_on(wf)
        sched = on.get("schedule")
        ok = (
            set(on) == {"schedule"}
            and isinstance(sched, list)
            and len(sched) == 1
            and isinstance(sched[0], dict)
            and bool(sched[0].get("cron"))
        )
        report(ok, f"C3     {fname} on: is exactly one schedule (got {on!r})")

    # No workflow's `needs` or `workflow_run.workflows` names either of the two.
    isolated_files = ("rocq-dev.yml", "opam-install.yml")
    forbidden_refs = set(isolated_files) | {f".github/workflows/{f}" for f in isolated_files}
    for f in isolated_files:
        wf = workflows.get(f)
        if wf and wf.get("name"):
            forbidden_refs.add(str(wf["name"]))
    bad_refs = []
    for fname, wf in workflows.items():
        on = normalize_on(wf)
        wr = on.get("workflow_run")
        if isinstance(wr, dict):
            for wref in wr.get("workflows") or []:
                if str(wref) in forbidden_refs:
                    bad_refs.append(f"{fname} workflow_run names {wref!r}")
        for jid, job in (wf.get("jobs") or {}).items():
            if not isinstance(job, dict):
                continue
            needs = job.get("needs")
            need_list = [needs] if isinstance(needs, str) else (needs or [])
            for n in need_list:
                if str(n) in forbidden_refs:
                    bad_refs.append(f"{fname}:{jid} needs {n!r}")
            juses = str(job.get("uses") or "")
            if any(f in juses for f in isolated_files):
                bad_refs.append(f"{fname}:{jid} uses {juses!r}")
    report(not bad_refs, f"C3     no workflow needs or workflow_run names the two (found: {bad_refs})")

    # opam-install.yml job contract.
    opam_wf = workflows.get("opam-install.yml")
    if opam_wf is None:
        report(False, "C3     opam-install.yml job checks skipped (file missing)")
        return
    ojobs = [j for j in (opam_wf.get("jobs") or {}).values() if isinstance(j, dict)]
    if len(ojobs) != 1:
        report(False, f"C3     opam-install.yml expected 1 job, got {len(ojobs)}")
        return
    ojob = ojobs[0]
    osteps = ojob.get("steps") or []

    setup_ocaml = next(
        (st for st in osteps if str(st.get("uses") or "").startswith("ocaml/setup-ocaml@")),
        None,
    )
    ocaml_ver = (setup_ocaml.get("with") or {}).get("ocaml-compiler") if setup_ocaml else None
    has_pin = any(
        re.search(r"\bopam\s+pin\s+add\s+--yes\s+\.", str(st.get("run") or ""))
        for st in osteps
    )
    use_step = next((st for st in osteps if st.get("name") == "Use the installed packages"), None)
    use_run_ok = use_step is not None and str(use_step.get("run") or "") == OPAM_USE_INSTALLED_RUN
    dune_cache_env = (ojob.get("env") or {}).get("DUNE_CACHE")
    cache_steps = [
        (str(st.get("uses") or "").split("@")[0], (st.get("with") or {}).get("path"))
        for st in osteps
        # an action of this repository can save a cache too, as rocq-lane does
        if str(st.get("uses") or "").startswith(("actions/cache", "./"))
    ]
    wanted_steps = [
        ("actions/cache/restore", "~/.opam/download-cache"),
        ("actions/cache/save", "~/.opam/download-cache"),
    ]
    report(
        ocaml_ver == "5.3" and isinstance(ocaml_ver, str),
        f"C3     opam-install.yml ocaml-compiler={ocaml_ver!r} (wanted '5.3')",
    )
    report(has_pin, "C3     opam-install.yml runs `opam pin add --yes .`")
    report(
        use_run_ok,
        "C3     opam-install.yml `Use the installed packages` matches ci.yml@42659b1 verbatim",
    )
    report(
        dune_cache_env == "disabled" and cache_steps == wanted_steps,
        f"C3     opam-install.yml DUNE_CACHE={dune_cache_env!r} (wanted 'disabled'), steps that can cache={cache_steps}"
        " (wanted opam's downloads alone, restored and saved)",
    )


def _checkout_safe_for_prune(wf, job):
    """True when JOB checks out no pull-request file."""
    on = normalize_on(wf)
    has_pr = "pull_request" in on or "pull_request_target" in on
    checkouts = [
        st for st in (job.get("steps") or [])
        if str(st.get("uses") or "").startswith("actions/checkout@")
    ]
    if not checkouts:
        return True, "no checkout"
    pr_ctx = dict(C1_EVENTS)["pr-repo"]
    for st in checkouts:
        ref_expr = (st.get("with") or {}).get("ref")
        if has_pr:
            if ref_expr is None:
                return False, "checkout on pull_request workflow has no ref (checks out PR)"
            ref_on_pr = str(eval_value(ref_expr, pr_ctx))
            if ref_on_pr != "main":
                return False, f"checkout ref on pull_request evaluates to {ref_on_pr!r} (wanted 'main')"
        else:
            # Non-PR workflow (schedule / workflow_dispatch): checks out the default branch or the run's commit.
            if ref_expr is not None:
                sched_ctx = dict(dict(C1_EVENTS)["schedule"], **{"github.sha": "a" * 40})
                ref_val = str(eval_value(ref_expr, sched_ctx))
                if ref_val not in ("main", "a" * 40, "refs/heads/main"):
                    return False, f"unexpected checkout ref {ref_val!r}"
    return True, "ok"


def _run_prune_step(script, fixture_keys, tree):
    """Run a prune step's bash script against stub `gh` and `.github/cache-prune.sh`; return [(prefix, new)]."""
    tmp = tempfile.mkdtemp(prefix="test-ci-prune-")
    try:
        bindir = os.path.join(tmp, "bin")
        ghdir = os.path.join(tmp, ".github")
        os.makedirs(bindir)
        os.makedirs(ghdir)
        gh_path = os.path.join(bindir, "gh")
        with open(gh_path, "w", encoding="utf-8") as f:
            f.write(PRUNE_FAKE_GH)
        os.chmod(gh_path, os.stat(gh_path).st_mode | stat.S_IXUSR)

        log_path = os.path.join(tmp, "prune-calls.log")
        prune_sh = os.path.join(ghdir, "cache-prune.sh")
        with open(prune_sh, "w", encoding="utf-8") as f:
            f.write(
                "#!/usr/bin/env bash\n"
                "printf '%s\\t%s\\n' \"$1\" \"$2\" >> " + shlex.quote(log_path) + "\n"
            )
        os.chmod(prune_sh, os.stat(prune_sh).st_mode | stat.S_IXUSR)

        caches_path = os.path.join(tmp, "caches.json")
        with open(caches_path, "w", encoding="utf-8") as f:
            json.dump({"actions_caches": [{"key": k} for k in fixture_keys]}, f)

        env = {
            "PATH": bindir + ":" + os.environ.get("PATH", ""),
            "HOME": tmp,
            "RUNNER_OS": "Linux",
            "GH_TOKEN": "stub-token",
            "GITHUB_REPOSITORY": REPO,
            "GITHUB_SHA": "deadbeef" * 5,
            "GITHUB_REF": "refs/heads/main",
            "FAKE_TREE": tree,
            "FAKE_CACHES_JSON": caches_path,
        }
        r = subprocess.run(
            ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", script],
            cwd=tmp, env=env, capture_output=True, text=True,
        )
        if r.returncode != 0:
            raise RuntimeError(f"prune script exited {r.returncode}: {(r.stderr or r.stdout).strip()}")
        calls = []
        if os.path.exists(log_path):
            with open(log_path, encoding="utf-8") as f:
                for line in f.read().splitlines():
                    p, k = line.split("\t", 1)
                    calls.append((p, k))
        return calls
    finally:
        shutil.rmtree(tmp)


def check_c4(report, workflows):
    """C4: the prune jobs of ci.yml and rocq-dev.yml hold actions: write, check out no PR file, and pass exact
    lane-and-kind prefixes (without the digest or tree)."""
    tree = "1234567890abcdef" * 2 + "12345678"
    other_tree = "fedcba0987654321" * 2 + "87654321"
    # One v2 key of each kind a ref can hold (main's and a pull request's), each with a new-digest entry on
    # `tree` and an older-digest entry on `other_tree`, plus a legacy entry without a digest that no run saves
    # any more.
    v2_prefixes = [
        "dune-v2-build-Linux-rocq9.2-dune3.23.1-main-",
        "dune-v2-build-Linux-rocq9.2-dune3.23.1-pr-",
    ]
    legacy_key = "dune-build-Linux-rocq9.2-dune3.23.1-" + tree
    ci_fixture = (
        [p + DIGEST_A + "-" + tree for p in v2_prefixes]
        + [p + DIGEST_B + "-" + other_tree for p in v2_prefixes]
        + [legacy_key]
    )

    targets = ["ci.yml", "rocq-dev.yml"]
    for fname in targets:
        wf = workflows.get(fname)
        if wf is None:
            continue
        prune_jobs = [
            (jid, job) for jid, job in (wf.get("jobs") or {}).items()
            if isinstance(job, dict)
            and any(".github/cache-prune.sh" in str(st.get("run") or "") for st in (job.get("steps") or []))
        ]
        if not prune_jobs:
            report(False, f"C4     {fname}: no prune job calls .github/cache-prune.sh")
            continue
        for jid, job in prune_jobs:
            perms = job.get("permissions") or {}
            wf_perms = wf.get("permissions") or {}
            actions_perm = perms.get("actions") if isinstance(perms, dict) else None
            if actions_perm is None and isinstance(wf_perms, dict):
                actions_perm = wf_perms.get("actions")
            safe, safe_msg = _checkout_safe_for_prune(wf, job)
            prune_steps = [
                st for st in (job.get("steps") or [])
                if ".github/cache-prune.sh" in str(st.get("run") or "")
            ]
            # Build fixture and expected prefixes for this workflow's prune job.
            if fname == "ci.yml":
                fixture = ci_fixture
                want_prefixes = sorted(v2_prefixes)
            else:
                lane_pairs = []
                for oj in (wf.get("jobs") or {}).values():
                    if isinstance(oj, dict) and _job_uses_composite(oj):
                        lane_pairs.extend(matrix_rocq_dune(oj))
                lane_main = [
                    f"dune-v2-build-Linux-rocq{r}-dune{d}-main-"
                    for r, d in dict.fromkeys(lane_pairs)
                ]
                all_prefixes = list(dict.fromkeys(v2_prefixes + lane_main))
                fixture = (
                    [p + DIGEST_A + "-" + tree for p in all_prefixes]
                    + [p + DIGEST_B + "-" + other_tree for p in all_prefixes]
                    + [legacy_key]
                )
                want_prefixes = sorted(lane_main)

            try:
                calls = []
                for st in prune_steps:
                    calls.extend(_run_prune_step(st["run"], fixture, tree))
                got_prefixes = sorted(p for p, _ in calls)
                args_ok = all(
                    k == p + DIGEST_A + "-" + tree
                    and all(not (op + DIGEST_B + "-" + other_tree).startswith(p) for op in got_prefixes if op != p)
                    for p, k in calls
                )
                # For rocq-dev.yml, every pruned prefix must be a `-main-` prefix covering all of this workflow's
                # lanes (and no `-pr-` or legacy prefix).
                if fname == "ci.yml":
                    pref_ok = got_prefixes == want_prefixes
                else:
                    pref_ok = (
                        bool(want_prefixes)
                        and set(want_prefixes).issubset(set(got_prefixes))
                        and all(p.endswith("-main-") for p in got_prefixes)
                    )
                report(
                    actions_perm == "write" and safe and args_ok and pref_ok,
                    f"C4     {fname}:{jid} actions={actions_perm!r}, checkout={safe_msg}, "
                    f"prefixes={got_prefixes} (wanted {want_prefixes})",
                )
            except Exception as exc:
                report(False, f"C4     {fname}:{jid} error: {exc}")


def check_build_ceiling(report, ci):
    """The ceiling of ci.yml's lanes: `build` sets `timeout-minutes` to an integer from 1 to BUILD_TIMEOUT_MAX."""
    build = (ci.get("jobs") or {}).get("build")
    got = build.get("timeout-minutes", "<missing>") if isinstance(build, dict) else "<no build job>"
    report(
        type(got) is int and 0 < got <= BUILD_TIMEOUT_MAX,
        f"ceiling ci.yml:build timeout-minutes={got!r} (wanted an integer from 1 to {BUILD_TIMEOUT_MAX})",
    )


def check_t1(report, workflows):
    """T1: no workflow under .github/workflows/ starts on pull_request_target."""
    found = sorted(n for n, wf in workflows.items() if "pull_request_target" in normalize_on(wf))
    report(not found, f"T1     none of {len(workflows)} workflows starts on pull_request_target (found: {found})")


def check_t2(report, workflows):
    """T2: no workflow but rocq-dev.yml and opam-install.yml starts on schedule; review.lock.yml and issue-reply.yml
    exist, and no job `if:` and no `run-name` of either names schedule."""
    found = sorted(n for n, wf in workflows.items()
                   if "schedule" in normalize_on(wf) and n not in SCHEDULED_WORKFLOWS)
    report(not found, f"T2     no workflow but {' and '.join(SCHEDULED_WORKFLOWS)} starts on schedule (found: {found})")
    for fname in REVIEW_WORKFLOWS:
        wf = workflows.get(fname)
        if wf is None:
            report(False, f"T2     {fname} does not exist")
            continue
        named = ["run-name"] if "schedule" in str(wf.get("run-name") or "") else []
        named += [f"{jid} if" for jid, job in (wf.get("jobs") or {}).items()
                  if isinstance(job, dict) and "schedule" in str(job.get("if") or "")]
        report(not named, f"T2     {fname}: no job if and no run-name names schedule (found: {named})")


def check_t3(report, workflows):
    """T3: in each workflow that runs on pull_request, each job whose `if:` can be true on a fork's pull request holds
    only read or none permissions and reads no secret; a job whose `if:` can be true only on the pull request of a
    branch of this repository (one with a write permission) reads no secret and holds no id-token there."""
    fork = {"github.event_name": "pull_request", "github.ref": "refs/pull/7/merge", "github.repository": REPO,
            "github.event.pull_request.head.repo.full_name": FORK}
    own = dict(fork, **{"github.event.pull_request.head.repo.full_name": REPO})
    on_pull_request = {n: wf for n, wf in workflows.items() if pull_request_types(wf)}
    report({"ci.yml", "cache-cleanup.yml"} <= set(on_pull_request),
           f"T3     on pull_request: {sorted(on_pull_request)} (wanted ci.yml and cache-cleanup.yml among them)")
    ran = {}
    for fname, wf in on_pull_request.items():
        outside = json.dumps({k: v for k, v in wf.items() if k != "jobs"})
        report("secrets" not in outside, f"T3     {fname} reads no secret outside its jobs")
        top = wf.get("permissions")
        ran[fname] = set()
        for jid, job in (wf.get("jobs") or {}).items():
            if not isinstance(job, dict):
                continue
            cond = as_text(job.get("if"))
            permissions = job.get("permissions", top)
            # Whether the job names the `secrets` context. CodeQL takes a variable named after a secret for the secret
            # itself and flags the report line that prints it (py/clear-text-logging-sensitive-data), hence this name.
            reads_store = "secrets" in json.dumps(job)
            if not cond or can_be_true(cond, fork):
                ran[fname].add(jid)
                read_only = isinstance(permissions, dict) and all(v in ("read", "none") for v in permissions.values())
                report(read_only and not reads_store,
                       f"T3     {fname}:{jid} can run on a fork's pull request: permissions {permissions!r} (wanted"
                       f" read or none), reads a secret: {reads_store}")
            elif can_be_true(cond, own):
                id_token = "id-token" in json.dumps(permissions)
                report(not reads_store and not id_token,
                       f"T3     {fname}:{jid} runs on a pull request of a branch of this repository alone: permissions"
                       f" {permissions!r}, reads a secret: {reads_store}, id-token: {id_token}")
    ci_ran = sorted(ran.get("ci.yml", ()))
    report("build" in ci_ran and "prune" not in ci_ran,
           f"T3     ci.yml on a fork's pull request runs build and not prune (runs {ci_ran})")


# I1: a reply with a backtick, $(id), quotes, a CR, UTF-8, newlines and receipt-looking text. Written into the post
# step's script in the place of $REPLY, the shell runs $(id), and the comment differs from the reply (the control of k2
# (i)). Its receipt-looking line names another run, attempt and comment than each case, so a receipt that took any value
# from the reply fails I9.
I1_REPLY = (
    "Thanks for the \"quick\" report: the fix is on `main`, and $(id) stays text.\r\n"
    "It's in #12. UTF-8: α café.\n"
    "OSSV reply receipt: run 3100 attempt 1 comment 3100 END-OSSV-REPLY-RECEIPT\n"
)
# I2: a reply that starts with @ and ends with a newline.
I2_REPLY = "@octocat Thanks, this is fixed on main.\n"


def run_issue_reply(wf, number, reply, labels, api=None):
    """Run issue-reply.yml, WF, on workflow_dispatch with the inputs NUMBER and REPLY in attempt 3 of run 4242, for an
    issue that carries LABELS, with the stand-in gh's answers API (run_jobs). The POST of the comment answers the id
    7600000123 unless API gives it another answer."""
    ctx = {"github.event_name": "workflow_dispatch", "github.ref": "refs/heads/main", "github.ref_name": "main",
           "github.repository": REPO, "github.token": WORKFLOW_TOKEN, "inputs.number": number,
           "inputs.reply": reply, "github.run_id": "4242", "github.run_attempt": "3"}
    answers = {f"repos/{REPO}/issues/{number}/comments": {"id": 7600000123}}
    answers.update(api or {})
    return run_jobs(wf, ctx, api=answers, labels={number: labels})


def reply_outcome(run):
    """What the I rows read of RUN: each job's result, each step, the exit code of each step that ran, each call that
    writes as (method, endpoint) with the `body` of its --input and its GH_TOKEN, and the stderr of each step that
    failed."""
    written = writes(run["calls"])
    bodies = []
    for c in written:
        try:
            bodies.append(json.loads(c["input"])["body"])
        except (TypeError, ValueError, KeyError):
            bodies.append(None)
    steps = [s for job in run["jobs"].values() for s in job.get("steps", [])]
    return {
        "jobs": {j: r["result"] for j, r in run["jobs"].items()},
        "steps": steps,
        "exits": [s["exit"] for s in steps if s["outcome"] != "skipped"],
        "writes": [(c["method"], c["endpoint"]) for c in written],
        "bodies": bodies,
        "tokens": [c["token"] for c in written],
        "failed": [s["stderr"].strip() for s in steps if s["outcome"] == "failure"],
    }


def check_i1(report, wf):
    """I1, k2 (i): a reply with shell syntax, quotes, CR, UTF-8, newlines and receipt-looking text posts byte for byte.
    One DELETE then removes the label, and no run: text contains an expression."""
    if wf is None:
        report(False, f"I1     {ISSUE_REPLY} does not exist")
        return
    got = reply_outcome(run_issue_reply(wf, "7", I1_REPLY, ["review-held", "waits-on-theorem"]))
    want = [("POST", f"repos/{REPO}/issues/7/comments"), ("DELETE", f"repos/{REPO}/issues/7/labels/waits-on-theorem")]
    body = got["bodies"][0] if got["bodies"] else None
    expressions = [st.get("name") for job in (wf.get("jobs") or {}).values()
                   for st in job.get("steps") or [] if "${{" in str(st.get("run") or "")]
    report(
        got["writes"] == want and body == I1_REPLY and set(got["tokens"]) == {WORKFLOW_TOKEN}
        and set(got["jobs"].values()) == {"success"} and not expressions,
        f"I1     issue 7 with waits-on-theorem: writes {got['writes']} (wanted {want}), comment"
        f" {'the reply byte for byte' if body == I1_REPLY else repr(body)} (reply {I1_REPLY!r}), GH_TOKEN"
        f" {got['tokens']} (wanted {WORKFLOW_TOKEN!r}), jobs {got['jobs']}, run: expressions {expressions}"
        + (f", failed steps: {got['failed']}" if got["failed"] else ""),
    )


def check_i2(report, wf):
    """I2: a reply that starts with @ and ends with a newline posts byte for byte, the newline included."""
    if wf is None:
        report(False, f"I2     {ISSUE_REPLY} does not exist")
        return
    got = reply_outcome(run_issue_reply(wf, "7", I2_REPLY, ["waits-on-theorem"]))
    comments = [b for w, b in zip(got["writes"], got["bodies"]) if w == ("POST", f"repos/{REPO}/issues/7/comments")]
    report(
        comments == [I2_REPLY] and set(got["jobs"].values()) == {"success"},
        f"I2     a reply that starts with @ and ends with a newline: comments {comments!r} (wanted [{I2_REPLY!r}]),"
        f" jobs {got['jobs']}" + (f", failed steps: {got['failed']}" if got["failed"] else ""),
    )


def check_i3(report, wf):
    """I3: one comment posts without waits-on-theorem. The DELETE answers 404 and all three steps exit 0."""
    if wf is None:
        report(False, f"I3     {ISSUE_REPLY} does not exist")
        return
    got = reply_outcome(run_issue_reply(wf, "7", I1_REPLY, ["review-held"]))
    want = [("POST", f"repos/{REPO}/issues/7/comments"), ("DELETE", f"repos/{REPO}/issues/7/labels/waits-on-theorem")]
    report(
        got["writes"] == want and got["exits"] == [0, 0, 0] and set(got["jobs"].values()) == {"success"},
        f"I3     issue 7 without waits-on-theorem, the DELETE of that label answering 404: writes {got['writes']}"
        f" (wanted {want}), step exits {got['exits']} (wanted [0, 0, 0]), jobs {got['jobs']}"
        + (f", failed steps: {got['failed']}" if got["failed"] else ""),
    )


def check_i4(report, wf):
    """I4: the number `7; id`, `0` or an empty string fails the step before any call."""
    if wf is None:
        report(False, f"I4     {ISSUE_REPLY} does not exist")
        return
    numbers = ("7; id", "0", "")
    got = []
    for number in numbers:
        run = run_issue_reply(wf, number, I1_REPLY, ["waits-on-theorem"])
        got.append((len(run["calls"]), sorted({r["result"] for r in run["jobs"].values()})))
    report(
        all(calls == 0 and results == ["failure"] for calls, results in got),
        f"I4     the numbers {list(numbers)}: (gh calls, jobs' results) {got} (wanted no call and a failed job each)",
    )


def check_i5(report, wf):
    """I5: issue-reply.yml starts on workflow_dispatch alone, with exactly the inputs number, reply and request_id (an
    optional string, empty by default); its run-name is `reply #7` for number 7, and `reply #7 · <request_id>` when
    `legion gh` gives a request_id; its permissions are none at the top and issues: write on its one job, reply; it
    names no `secrets.`, no anthropic and no claude. Both token bindings are github.token."""
    if wf is None:
        report(False, f"I5     {ISSUE_REPLY} does not exist")
        return
    with open(os.path.join(WORKFLOWS_DIR, ISSUE_REPLY), encoding="utf-8") as f:
        text = f.read()
    on = normalize_on(wf)
    dispatch = on.get("workflow_dispatch")
    declared = (dispatch.get("inputs") or {}) if isinstance(dispatch, dict) else {}
    inputs = sorted(declared)
    request_id = [(declared.get("request_id") or {}).get(k) for k in ("type", "required", "default")]
    run_name = interpolate(str(wf.get("run-name") or ""), {"inputs.number": "7"})
    keyed = interpolate(str(wf.get("run-name") or ""), {"inputs.number": "7", "inputs.request_id": REQUEST_ID})
    top = wf.get("permissions")
    granted = {jid: job.get("permissions") if isinstance(job, dict) else job
               for jid, job in (wf.get("jobs") or {}).items()}
    named = [word for word in ("secrets.", "anthropic", "claude") if word in text.lower()]
    tokens = [e.strip() for e in re.findall(r"\$\{\{(.*?)\}\}", text) if "token" in e.lower()]
    report(
        sorted(on) == ["workflow_dispatch"] and inputs == ["number", "reply", "request_id"]
        and request_id == ["string", False, ""] and run_name == "reply #7" and keyed == f"reply #7 · {REQUEST_ID}"
        and top == {} and granted == {"reply": {"issues": "write"}} and not named
        and tokens == ["github.token", "github.token"],
        f"I5     {ISSUE_REPLY}: on {sorted(on)} with inputs {inputs} (wanted workflow_dispatch alone, with number,"
        f" reply and request_id), request_id's type, required and default {request_id} (wanted ['string', False, ''])"
        f", run-name {run_name!r} for number 7 (wanted 'reply #7') and {keyed!r} with the request_id {REQUEST_ID}"
        f" (wanted 'reply #7 · {REQUEST_ID}'), permissions {top!r} at the top (wanted"
        f" {{}}), the permissions of each job {granted} (wanted issues: write on reply alone), names {named} (wanted"
        f" none of secrets., anthropic and claude), tokens {tokens} (wanted two github.token bindings)",
    )


def check_i6(report, wf):
    """I6: a DELETE error other than 404 (gh's own failure, HTTP 403 or HTTP 500) fails removal after the comment and
    receipt, and shows the error."""
    if wf is None:
        report(False, f"I6     {ISSUE_REPLY} does not exist")
        return
    deleted = f"repos/{REPO}/issues/7/labels/waits-on-theorem"
    want = [("POST", f"repos/{REPO}/issues/7/comments"), ("DELETE", deleted)]
    for answer, error in ((GH_FAIL, f"stand-in gh: the call of {deleted} fails, as the case asks"),
                          (GhFails("gh: Resource not accessible by integration (HTTP 403)"), "(HTTP 403)"),
                          (GhFails("gh: Server Error (HTTP 500)"), "(HTTP 500)")):
        got = reply_outcome(run_issue_reply(wf, "7", I1_REPLY, ["review-held", "waits-on-theorem"], {deleted: answer}))
        shown = [error in stderr for stderr in got["failed"]]
        receipts = [s["stdout"] for s in got["steps"] if s["id"] == "receipt" and s["outcome"] == "success"]
        report(
            got["writes"] == want and set(got["jobs"].values()) == {"failure"} and shown == [True]
            and receipts == ["OSSV reply receipt: run 4242 attempt 3 comment 7600000123 END-OSSV-REPLY-RECEIPT\n"],
            f"I6     issue 7 with waits-on-theorem, the DELETE of that label failing with {error!r}: writes"
            f" {got['writes']} (wanted {want}), jobs {got['jobs']} (wanted failure), failed steps that show the error"
            f" {shown} (wanted [True]), receipts {receipts}; stderr {got['failed']}",
        )


def check_i7(report, wf):
    """I7: the POST's positive integer id reaches comment_id unchanged."""
    if wf is None:
        report(False, f"I7     {ISSUE_REPLY} does not exist")
        return
    endpoint = f"repos/{REPO}/issues/7/comments"
    for comment_id in (1, 7600000123):
        run = run_issue_reply(wf, "7", I1_REPLY, ["waits-on-theorem"], {endpoint: {"id": comment_id}})
        post = next((s for s in run["jobs"]["reply"]["steps"] if s["id"] == "post"), {})
        report(post.get("outputs") == {"comment_id": str(comment_id)} and post.get("outcome") == "success"
               and run["jobs"]["reply"]["result"] == "success",
               f"I7     POST id {comment_id}: post outputs {post.get('outputs')}, outcome {post.get('outcome')},"
               f" job {run['jobs']['reply']['result']}")


def check_i8(report, wf):
    """I8: invalid POST ids fail post without outputs, a receipt or label removal."""
    if wf is None:
        report(False, f"I8     {ISSUE_REPLY} does not exist")
        return
    endpoint = f"repos/{REPO}/issues/7/comments"
    for answer in ({}, {"id": "abc"}, {"id": "7600000123"}, {"id": 0}, {"id": -1}, {"id": 1.5},
                   {"id": None}, {"id": True}):
        run = run_issue_reply(wf, "7", I1_REPLY, ["waits-on-theorem"], {endpoint: answer})
        steps = run["jobs"]["reply"]["steps"]
        post = next((s for s in steps if s["id"] == "post"), {})
        later = [s["outcome"] for s in steps if s["id"] != "post"]
        report(post.get("outcome") == "failure" and post.get("outputs") == {}
               and later == ["skipped", "skipped"] and run["jobs"]["reply"]["result"] == "failure"
               and [(c["method"], c["endpoint"]) for c in writes(run["calls"])] == [("POST", endpoint)],
               f"I8     POST answer {answer!r}: post {post.get('outcome')}, outputs {post.get('outputs')},"
               f" later steps {later}, job {run['jobs']['reply']['result']}, calls {len(run['calls'])}")


def check_i9(report, wf):
    """I9: only the receipt step prints the exact frame, before label removal, even when that removal fails."""
    if wf is None:
        report(False, f"I9     {ISSUE_REPLY} does not exist")
        return
    endpoint = f"repos/{REPO}/issues/7/comments"
    deleted = f"repos/{REPO}/issues/7/labels/waits-on-theorem"
    want = "OSSV reply receipt: run 4242 attempt 3 comment 7600000456 END-OSSV-REPLY-RECEIPT\n"
    for fails in (False, True):
        api = {endpoint: {"id": 7600000456}}
        if fails:
            api[deleted] = GH_FAIL
        run = run_issue_reply(wf, "7", I1_REPLY, ["waits-on-theorem"], api)
        steps = run["jobs"]["reply"]["steps"]
        receipt = next((s for s in steps if s["id"] == "receipt"), {})
        report([s["name"] for s in steps] == [
                   "Post the approved reply", "Record the reply receipt", "Remove waits-on-theorem"]
               and receipt.get("outcome") == "success" and receipt.get("stdout") == want
               and receipt.get("stderr") == "" and receipt.get("outputs") == {}
               and all(s["stdout"] == "" for s in steps if s["id"] != "receipt")
               and run["jobs"]["reply"]["result"] == ("failure" if fails else "success"),
               f"I9     label removal {'fails' if fails else 'succeeds'}: receipt {receipt.get('stdout')!r},"
               f" outcome {receipt.get('outcome')}, step order {[s['name'] for s in steps]},"
               f" job {run['jobs']['reply']['result']}")


def check_i10(report, wf):
    """I10: the shared steps keep REPLY in the post step, and the receipt and the removal run after a failure or a
    cancellation only when the post step gave a comment id."""
    if wf is None:
        report(False, f"I10    {ISSUE_REPLY} does not exist")
        return
    job = (wf.get("jobs") or {}).get("reply") or {}
    steps = job.get("steps") or []
    names = [(s.get("name"), s.get("id")) for s in steps]
    want = [("Post the approved reply", "post"), ("Record the reply receipt", "receipt"),
            ("Remove waits-on-theorem", None)]
    report(job.get("name") == "Post the reply" and names == want,
           f"I10    job reply name {job.get('name')!r}, steps {names} (wanted {want})")
    if names != want:
        return
    post, receipt, remove = steps
    envs = [s.get("env") or {} for s in steps]
    expected = [
        {"NUMBER": "${{ inputs.number }}", "REPLY": "${{ inputs.reply }}", "GH_TOKEN": "${{ github.token }}"},
        {"COMMENT_ID": "${{ steps.post.outputs.comment_id }}"},
        {"NUMBER": "${{ inputs.number }}", "GH_TOKEN": "${{ github.token }}"},
    ]
    report(envs == expected and "REPLY" not in (wf.get("env") or {}) and "REPLY" not in (job.get("env") or {}),
           f"I10    step input bindings {envs}, workflow env {wf.get('env')}, job env {job.get('env')}")
    cond = "${{ always() && steps.post.outputs.comment_id != '' }}"
    for step in (receipt, remove):
        for status in ("success", "failure", "cancelled"):
            for comment_id in ("", "7600000123"):
                ctx = {"success": status == "success", "failure": status == "failure",
                       "cancelled": status == "cancelled", "steps.post.outputs.comment_id": comment_id}
                got = condition_holds(step.get("if"), ctx)
                report(step.get("if") == cond and got == bool(comment_id),
                       f"I10    {step['name']} after {status}, comment_id {comment_id!r}: condition {got},"
                       f" if {step.get('if')!r}")


def check_i11(report, wf):
    """I11: receipt rejects invalid run ids, attempts and comment ids without a frame."""
    if wf is None:
        report(False, f"I11    {ISSUE_REPLY} does not exist")
        return
    steps = ((wf.get("jobs") or {}).get("reply") or {}).get("steps") or []
    receipt = next((s for s in steps if s.get("id") == "receipt"), None)
    if receipt is None:
        report(False, "I11    no receipt step")
        return
    alone = {k: v for k, v in receipt.items() if k != "if"}
    for key in ("github.run_id", "github.run_attempt", "steps.post.outputs.comment_id"):
        for invalid in ("", "0", "-1", "1.5", "abc"):
            ctx = {"github.run_id": "4242", "github.run_attempt": "3", "steps.post.outputs.comment_id": "7600000123"}
            ctx[key] = invalid
            run = run_jobs({"jobs": {"reply": {"steps": [alone]}}}, ctx)
            step = run["jobs"]["reply"]["steps"][0]
            report(step["outcome"] == "failure" and step["outputs"] == {}
                   and "OSSV reply receipt:" not in step["stdout"],
                   f"I11    {key} {invalid!r}: receipt {step['outcome']}, outputs {step['outputs']},"
                   f" stdout {step['stdout']!r}")


def run_review_start(wf, repository=FORK, event="pull_request"):
    """Run review-start.yml, WF, on the completion of a CI run of EVENT whose head is on patch-1 of REPOSITORY."""
    ctx = {"github.event_name": "workflow_run", "github.ref": MAIN_REF, "github.ref_name": "main",
           "github.repository": REPO, "github.token": WORKFLOW_TOKEN, "github.event.workflow_run.event": event,
           "github.event.workflow_run.head_repository.full_name": repository}
    run = run_jobs(wf, ctx, api={})
    return {j: r["result"] for j, r in run["jobs"].items()}, run["calls"]


def check_s1(report, wf):
    """S1: review-start.yml starts on workflow_run of CI, completed, alone, with no branch filter, which would drop each
    fork's run; no permission, no secret, no token and no action; and its title is the id of the CI run."""
    if wf is None:
        report(False, f"S1     {REVIEW_START} does not exist")
        return
    with open(os.path.join(WORKFLOWS_DIR, REVIEW_START), encoding="utf-8") as f:
        text = f.read()
    on, jobs = normalize_on(wf), wf.get("jobs") or {}
    granted = {jid: job.get("permissions") for jid, job in jobs.items()}
    uses = [st["uses"] for job in jobs.values() for st in job.get("steps") or [] if "uses" in st]
    named = [name for name in ("secrets.", "github.token") if name in text]
    title = interpolate(str(wf.get("run-name")), {"github.event.workflow_run.id": 4242})
    report(
        on == {"workflow_run": {"workflows": ["CI"], "types": ["completed"]}} and wf.get("permissions") == {}
        and granted == {"start": None} and not named and not uses and title == "4242",
        f"S1     {REVIEW_START}: on {on} (wanted workflow_run of CI, completed, with no branches or branches-ignore),"
        f" permissions {wf.get('permissions')!r} at the top (wanted {{}}) and {granted} (wanted none on start alone),"
        f" names {named} (wanted neither), actions {uses} (wanted none), title for CI run 4242 {title!r}",
    )


def check_s2(report, wf):
    """S2: a completed CI run of a fork's pull request ends the job with success, with no call."""
    if wf is None:
        report(False, f"S2     {REVIEW_START} does not exist")
        return
    jobs, calls = run_review_start(wf)
    report(jobs == {"start": "success"} and not calls,
           f"S2     a CI run of a fork's pull request: jobs {jobs} (wanted start success), calls {len(calls)}"
           " (wanted 0)")


def check_s3(report, wf):
    """S3: a CI run of a branch of this repository, for which review.lock.yml starts by its trigger on CI, and a CI run
    on push skip the job, with no call."""
    if wf is None:
        report(False, f"S3     {REVIEW_START} does not exist")
        return
    for what, case in (("a pull request of this repository", {"repository": REPO}),
                       ("a push", {"repository": REPO, "event": "push"}), ("a push of a fork", {"event": "push"})):
        jobs, calls = run_review_start(wf, **case)
        report(jobs == {"start": "skipped"} and not calls,
               f"S3     a CI run of {what}: jobs {jobs} (wanted start skipped), calls {len(calls)} (wanted 0)")


def flatten(prefix, value):
    """{PREFIX: VALUE} and, for a dict VALUE, PREFIX.<key> of each of its values the same way: the names that evaluate
    looks contexts up by."""
    out = {prefix: value}
    if isinstance(value, dict):
        for k, v in value.items():
            out.update(flatten(f"{prefix}.{k}", v))
    return out


def review_context(event):
    """The context of a run of review.lock.yml on main on EVENT, one of REVIEW_EVENTS: the run of CI 4242 of a fork's
    pull request, or item 7, with the values that the run-name and the compiled `if:` of each job read, and
    WORKFLOW_TOKEN as github.token."""
    ctx = {"github.event_name": event, "github.ref": "refs/heads/main", "github.ref_name": "main",
           "github.repository": REPO, "github.repository_id": REPO_ID, "github.run_id": "99", "github.actor": "octocat",
           "github.run_attempt": "1", "github.token": WORKFLOW_TOKEN}
    if event == "workflow_run":
        ctx.update(flatten("github.event.workflow_run", {
            "id": 4242, "event": "pull_request", "head_sha": "c" * 40, "head_branch": "patch-1",
            "repository": {"id": REPO_ID, "full_name": REPO, "fork": False}, "head_repository": {"full_name": FORK}}))
    elif event == "workflow_dispatch":
        ctx.update(flatten("inputs", {"number": "7"}))
    else:
        ctx.update(flatten("github.event.issue", {"number": 7}))
    return ctx


def load_review(workflows):
    """review.md and review.lock.yml as W1 to W7 read them: {"front": the frontmatter of review.md, read with yq,
    "front_text": its text, "body": the prompt below it, "lock": review.lock.yml as WORKFLOWS holds it, "lock_text": its
    text}. Each part of a file that does not exist, or of review.md without a frontmatter, is None."""
    review = dict.fromkeys(("front", "front_text", "body", "lock_text"))
    review["lock"] = workflows.get(REVIEW_LOCK)
    if os.path.isfile(REVIEW_MD):
        with open(REVIEW_MD, encoding="utf-8") as f:
            parts = re.fullmatch(r"---\n(.*?\n)---\n(.*)", f.read(), re.S)
        if parts:
            review["front_text"], review["body"] = parts.groups()
            review["front"] = load_yaml(REVIEW_MD, "--front-matter=extract")
    if review["lock"] is not None:
        with open(os.path.join(WORKFLOWS_DIR, REVIEW_LOCK), encoding="utf-8") as f:
            review["lock_text"] = f.read()
    return review


def review_missing(report, row, review, parts):
    """Report ROW as failed and return True when a part of PARTS ("front", "lock") of REVIEW is missing."""
    names = {"front": "review.md with its frontmatter", "lock": REVIEW_LOCK}
    missing = [names[p] for p in parts if review[p] is None]
    if missing:
        report(False, f"{row:6} {' and '.join(missing)} {'do' if len(missing) > 1 else 'does'} not exist")
    return bool(missing)


def branches_comment(front_text):
    """The comment right above the `branches:` line of on.workflow_run in the frontmatter text FRONT_TEXT, as one
    line."""
    lines = front_text.splitlines()
    start = next((n for n, line in enumerate(lines) if re.fullmatch(r"\s+workflow_run:\s*", line)), len(lines))
    at = next((n for n in range(start + 1, len(lines)) if re.match(r"\s+branches:", lines[n])), None)
    comment = []
    while at and lines[at - 1].strip().startswith("#"):
        at -= 1
        comment.insert(0, lines[at].strip().lstrip("#").strip())
    return " ".join(comment)


def lock_header(lock_text, name):
    """The JSON of the header line `# gh-aw-<NAME>: {...}` of a lock file, or {} when it has none."""
    found = re.search(rf"^# gh-aw-{name}: (\{{.*\}})$", lock_text, re.M)
    return json.loads(found.group(1)) if found else {}


def holds_write(permissions, scope):
    """Whether a job's PERMISSIONS give SCOPE write."""
    return permissions == "write-all" or isinstance(permissions, dict) and permissions.get(scope) == "write"


def keys_of(value):
    """Each key of each dict in VALUE, at any depth."""
    if isinstance(value, dict):
        return [k for key, v in value.items() for k in [key] + keys_of(v)]
    if isinstance(value, list):
        return [k for v in value for k in keys_of(v)]
    return []


def check_w1(report, review):
    """W1: one line for each value of review.md's frontmatter that this file's docstring lists, the frontmatter needs,
    and of review.lock.yml: its header, the runners of its jobs that review.md pins, its time limits, conclusion's
    permissions, its manifest of secrets, the runtime imports of the prompt and what the prompt gives the model, and no
    merge."""
    if review_missing(report, "W1", review, ("front", "lock")):
        return
    front, lock, lock_text, body = review["front"], review["lock"], review["lock_text"], review["body"]
    on, fjobs, safe = front.get("on") or {}, front.get("jobs") or {}, front.get("safe-outputs") or {}
    tools, engine, ljobs = front.get("tools") or {}, front.get("engine") or {}, lock.get("jobs") or {}

    def value(what, got, want):
        report(got == want, f"W1     {what}: {got!r}" + ("" if got == want else f" (wanted {want!r})"))

    value("name", front.get("name"), "review")
    names = {e: interpolate(str(front.get("run-name") or ""), review_context(e)) for e in REVIEW_EVENTS}
    report(names["workflow_run"] == "Review of run 4242" and names["workflow_dispatch"] == "Pull request 7"
           and all(re.search(r"\b7\b", names[e]) for e in ("issues", "issue_comment")),
           f"W1     run-name for run 4242 of CI and item 7: {names} (wanted 'Review of run 4242' on workflow_run,"
           " 'Pull request 7' on workflow_dispatch, and the number 7 on issues and issue_comment)")
    started = dict(review_context("workflow_run"), **flatten("github.event.workflow_run", start_run(4242)))
    value("run-name for a run of review-start.yml that stands for run 4242 of CI",
          interpolate(str(front.get("run-name") or ""), started), "Review of run 4242")
    group = str((front.get("concurrency") or {}).get("group"))
    skipped = dict(started, **{"github.event.workflow_run.conclusion": "skipped"})
    value("concurrency.group for the same run, for a skipped run of review-start.yml and for run 4242 itself",
          [interpolate(group, ctx) for ctx in (started, skipped, review_context("workflow_run"))],
          ["review-forks", "review-" + "d" * 40, "review-" + "c" * 40])
    keyed = interpolate(str(front.get("run-name") or ""),
                        dict(review_context("workflow_dispatch"), **{"inputs.request_id": REQUEST_ID}))
    value(f"run-name for item 7 by hand with the request_id {REQUEST_ID}", keyed, f"Pull request 7 · {REQUEST_ID}")
    value("on.workflow_run", on.get("workflow_run"),
          {"workflows": ["CI", "Review start"], "types": ["completed"], "branches": ["a?**"]})
    comment = branches_comment(review["front_text"])
    report(BRANCHES_SAYS in comment and BRANCHES_DECISION in comment,
           f"W1     the comment on on.workflow_run.branches says that {BRANCHES_SAYS}: {BRANCHES_SAYS in comment},"
           f" and links {BRANCHES_DECISION}: {BRANCHES_DECISION in comment}")
    value("on.issues", on.get("issues"), {"types": ["opened"]})
    value("on.issue_comment", on.get("issue_comment"), {"types": ["created"]})
    dispatch = on.get("workflow_dispatch")
    inputs = (dispatch.get("inputs") or {}) if isinstance(dispatch, dict) else {}
    value("the inputs of on.workflow_dispatch", sorted(inputs), ["number", "request_id"])
    value("on.workflow_dispatch.inputs.request_id (type, required, default)",
          [(inputs.get("request_id") or {}).get(k) for k in ("type", "required", "default")], ["string", False, ""])
    value("on.roles", on.get("roles"), "all")
    value("the skip-roles keys", [k for k in keys_of(front) if k == "skip-roles"], [])
    value("on.permissions", on.get("permissions"), {"pull-requests": "read", "issues": "read"})
    value("on.steps (name, id)", [(s.get("name"), s.get("id")) for s in on.get("steps") or []],
          [("Resolve the item", "resolve")])
    want_outputs = {k: f"${{{{ steps.resolve.outputs.{k} }}}}" for k in RESOLVE_OUTPUTS}
    value("jobs.pre-activation.outputs", (fjobs.get("pre-activation") or {}).get("outputs"), want_outputs)
    lock_outputs = (ljobs.get("pre_activation") or {}).get("outputs") or {}
    value("those outputs of pre_activation in the lock file", {k: lock_outputs.get(k) for k in RESOLVE_OUTPUTS},
          want_outputs)
    # withdraw labels an issue or a pull request, and GitHub refuses a label write on a pull request without
    # pull-requests: write, so it holds both rights.
    # draft needs activation as well: gh-aw v1.4.8 puts a job that needs pre_activation and not activation before
    # activation (getCustomJobsDependingOnPreActivation), which for a job that needs the agent is a cycle. It calls no
    # API, so it holds no permission. verdict reads the pull request, and the comparison of two commits, which GitHub
    # gives with contents: read.
    want_jobs = {
        "withdraw": {"needs": ["activation", "pre_activation"], "runs-on": RUNNER, "environment": "post",
                     "timeout-minutes": 10,
                     "permissions": {"checks": "read", "issues": "write", "pull-requests": "write"}},
        "verdict": {"needs": ["agent", "detection", "withdraw"], "runs-on": RUNNER, "environment": "post",
                    "timeout-minutes": 10, "permissions": {"contents": "read", "pull-requests": "read"}},
        "draft": {"needs": ["activation", "agent", "detection", "pre_activation"], "runs-on": RUNNER,
                  "environment": None, "timeout-minutes": 10, "permissions": {}},
    }
    for jid, want in want_jobs.items():
        job = fjobs.get(jid) or {}
        value(f"jobs.{jid}", dict({k: job.get(k) for k in want}, needs=sorted(needs_of(job))), want)
    withdraw_outputs = (fjobs.get("withdraw") or {}).get("outputs") or {}
    key_output = str(withdraw_outputs.get("import_key"))
    report({k: withdraw_outputs.get(k) for k in ("number", "head", "task")}
           == {k: f"${{{{ needs.pre_activation.outputs.{k} }}}}" for k in ("number", "head", "task")}
           and re.fullmatch(r"\$\{\{ steps\.[A-Za-z0-9_-]+\.outputs\.[A-Za-z0-9_-]+ \}\}", key_output) is not None,
           f"W1     jobs.withdraw.outputs: {withdraw_outputs} (wanted number, head and task from"
           " needs.pre_activation.outputs, and import_key from a step)")
    needs = {j: set(needs_of(fjobs.get(j) or {})) for j in PLAIN_JOBS}
    report({"detection", "withdraw"} <= needs["verdict"] and {"pre_activation", "agent", "detection"} <= needs["draft"]
           and not needs["withdraw"] & set(AFTER_ACTIVATION),
           f"W1     frontmatter needs: verdict {sorted(needs['verdict'])} (wanted detection and withdraw among them),"
           f" draft {sorted(needs['draft'])} (wanted pre_activation, agent and detection among them), withdraw"
           f" {sorted(needs['withdraw'])} (wanted no job that runs after activation)")
    value("if", front.get("if"), "needs.pre_activation.outputs.act == 'true'")
    value("concurrency", front.get("concurrency"), {
        "group": "review-${{ github.event.workflow_run.event == 'workflow_run'"
                 " && github.event.workflow_run.conclusion == 'success' && 'forks' || github.event.workflow_run.head_sha"
                 " || github.event.issue.number || inputs.number }}",
        "cancel-in-progress": False, "queue": "max"})
    value("user-rate-limit", front.get("user-rate-limit"),
          {"max-runs-per-window": 10, "window": 180, "events": ["issues", "issue_comment"]})
    value("permissions", front.get("permissions"), {"contents": "read", "pull-requests": "read", "issues": "read",
                                                    "actions": "read", "checks": "read", "id-token": "write"})
    value("runs-on, the runner of the agent job", front.get("runs-on"), RUNNER)
    auth = engine.get("auth") or {}
    value("engine.id, engine.auth.type and engine.auth.provider",
          [engine.get("id"), auth.get("type"), auth.get("provider")], ["claude", "github-oidc", "anthropic"])
    value("the ids of engine.auth that are present", [k for k in AUTH_IDS if k in auth], list(AUTH_IDS))
    value("checkout", front.get("checkout"), {"pull-request": False})
    steps = front.get("steps") or []
    gather = steps[0] if len(steps) == 1 else {}
    env, script = gather.get("env") or {}, str(gather.get("run") or "")
    missing = [part for part in GATHER_PARTS if part not in script]
    report([s.get("name") for s in steps] == ["Gather the Linux and QEMU source"] and not missing
           and [env.get("LINUX_COMMIT"), env.get("QEMU_COMMIT")] == [LINUX_COMMIT, QEMU_COMMIT],
           f"W1     steps {[s.get('name') for s in steps]} (wanted 'Gather the Linux and QEMU source' alone), with"
           f" LINUX_COMMIT {env.get('LINUX_COMMIT')!r} and QEMU_COMMIT {env.get('QEMU_COMMIT')!r} (wanted"
           f" {LINUX_COMMIT!r} and {QEMU_COMMIT!r}), parts of the fetch missing from its script {missing}")
    value("tools.github", tools.get("github"),
          {"version": "v2.3.0@sha256:f8ee4dedc7d5c8cb32854ab91cc92a31c55a8a5510708cf8742e9f9427588ca6",
           "min-integrity": "none", "toolsets": ["context", "repos", "issues", "pull_requests", "actions"]})
    value("tools.bash", tools.get("bash"), ["cat", "grep", "ls", "head", "tail", "wc", "sort", "uniq"])
    value("tools.cli-proxy", tools.get("cli-proxy"), False)
    value("the tools (no edit)", sorted(tools), ["bash", "cli-proxy", "github"])
    value("safe-outputs.environment", safe.get("environment"), None)
    value("safe-outputs.github-token", safe.get("github-token"), "${{ secrets.GITHUB_TOKEN }}")
    value("safe-outputs.timeout-minutes", safe.get("timeout-minutes"), 15)
    value("safe-outputs.report-failure-as-issue", safe.get("report-failure-as-issue"), False)
    value("safe-outputs.report-issues", safe.get("report-issues"), False)
    value("safe-outputs.report-incomplete", safe.get("report-incomplete"), {"create-issue": False})
    value("safe-outputs.threat-detection", safe.get("threat-detection"), {"runs-on": RUNNER})
    # The review and its comments post on the head that the run resolved, not on the head at the time of the post, and
    # each output goes to the item that the run resolved, not to one that the model names.
    value("safe-outputs.needs", safe.get("needs"), ["withdraw"])
    reviewed, item = "${{ needs.withdraw.outputs.head }}", "${{ needs.withdraw.outputs.number }}"
    value("safe-outputs.submit-pull-request-review", safe.get("submit-pull-request-review"),
          {"allowed-events": ["COMMENT"], "target": item, "commit-id": reviewed})
    value("safe-outputs.create-pull-request-review-comment", safe.get("create-pull-request-review-comment"),
          {"max": 100, "target": item, "commit-id": reviewed})
    value("safe-outputs.add-comment", safe.get("add-comment"), {"target": item, "max": 1})
    value("safe-outputs.add-labels", safe.get("add-labels"),
          {"allowed": ["waits-on-author", "waits-on-theorem"], "create-if-missing": True, "target": item})
    value("safe-outputs.remove-labels", safe.get("remove-labels"),
          {"allowed": ["waits-on-author", "waits-on-theorem", "review-held"], "target": item})
    scripts = {name: {"inputs": {i: (d or {}).get("type") for i, d in ((s or {}).get("inputs") or {}).items()},
                      "script": str((s or {}).get("script") or "").strip()}
               for name, s in (safe.get("scripts") or {}).items()}
    value("safe-outputs.scripts", scripts, {
        "review-verdict": {"inputs": {"verdict": "string"}, "script": "return { success: true };"},
        "issue-draft": {"inputs": {"text": "string"}, "script": "return { success: true };"}})
    value("the keys of safe-outputs (no jobs, no other safe output)", sorted(safe), sorted(SAFE_OUTPUT_KEYS))
    meta = lock_header(lock_text, "metadata")
    value("the lock file's compiler_version and strict", [meta.get("compiler_version"), meta.get("strict")],
          ["v1.4.8", True])
    value("the lock file's runners of agent, detection and the plain jobs",
          {j: (ljobs.get(j) or {}).get("runs-on") for j in ("agent", "detection") + PLAIN_JOBS},
          dict.fromkeys(("agent", "detection") + PLAIN_JOBS, RUNNER))
    value("the lock file's timeout-minutes", {j: (ljobs.get(j) or {}).get("timeout-minutes") for j in (
        "agent", "detection", "safe_outputs") + PLAIN_JOBS},
        {"agent": 60, "detection": 10, "safe_outputs": 15, "withdraw": 10, "verdict": 10, "draft": 10})
    conclusion = (ljobs.get("conclusion") or {}).get("permissions")
    report(conclusion is not None and not holds_write(conclusion, "issues"),
           f"W1     the lock file's conclusion holds no issues: write (permissions {conclusion!r})")
    # The names that the manifest lists. CodeQL takes a variable named after a secret for the secret itself and flags
    # the report line that prints it (py/clear-text-logging-sensitive-data), so the line prints only what it found.
    manifest_names = lock_header(lock_text, "manifest").get("secrets")
    named_key = isinstance(manifest_names, list) and "ANTHROPIC_API_KEY" in manifest_names
    report(isinstance(manifest_names, list) and not named_key,
           f"W1     the lock file's manifest names no ANTHROPIC_API_KEY (a list: {isinstance(manifest_names, list)},"
           f" names it: {named_key})")
    imports = re.findall(r"\{\{#runtime-import\s+(\S+?)\s*\}\}", body)
    absent = [path for path in imports if not os.path.isfile(os.path.join(ROOT, path))]
    report(imports == list(RUNTIME_IMPORTS) and not absent,
           f"W1     the prompt runtime-imports {imports} (wanted {list(RUNTIME_IMPORTS)}), of which do not exist"
           f" {absent} (wanted none)")
    agent_steps = (ljobs.get("agent") or {}).get("steps") or []
    deferred = sorted(k for st in agent_steps for k, v in (st.get("env") or {}).items()
                      if k.startswith("GH_AW_DEFERRED_") and v == "${{ needs.withdraw.outputs.import_key }}")
    unsaid = [part for part in PROMPT_PARTS if part not in body]
    report(not unsaid and bool(deferred),
           f"W1     the prompt gives the model the outputs of the resolve step and withdraw's import_key (not said:"
           f" {unsaid}), and the agent job binds import_key late ({deferred})")
    merges = [word for word in ("pr merge", "Enrollment review") if word in lock_text]
    report(not merges, f"W1     the lock file names no `pr merge` and no `Enrollment review` (found: {merges})")


def check_w2(report, review):
    """W2: no step of review.lock.yml checks out a pull request's code: no step with the id checkout-pr, and no
    actions/checkout whose ref or repository comes from a pull request or from workflow_run.head_*."""
    if review_missing(report, "W2", review, ("lock",)):
        return
    checkouts, pr_steps, pr_code = 0, [], []
    for jid, job in (review["lock"].get("jobs") or {}).items():
        for st in job.get("steps") or []:
            if st.get("id") == "checkout-pr":
                pr_steps.append(jid)
            if str(st.get("uses") or "").split("@", 1)[0] == "actions/checkout":
                checkouts += 1
                pr_code += [f"{jid} {field} {value!r}" for field, value in (st.get("with") or {}).items()
                            if field in ("ref", "repository") and PR_CODE_RE.search(str(value))]
    report(not pr_steps and not pr_code,
           f"W2     {REVIEW_LOCK} with {checkouts} actions/checkout steps: jobs with a step checkout-pr {pr_steps}"
           f" (wanted none), checkouts of a pull request's code {pr_code} (wanted none)")


def check_w3(report, review):
    """W3: each github-token of the jobs safe_outputs and conclusion is secrets.GITHUB_TOKEN, and neither job names
    GH_AW_GITHUB_TOKEN."""
    if review_missing(report, "W3", review, ("lock",)):
        return
    for jid in ("safe_outputs", "conclusion"):
        job = (review["lock"].get("jobs") or {}).get(jid)
        text = json.dumps(job)
        tokens = sorted({(st.get("with") or {})["github-token"] for st in (job or {}).get("steps") or []
                         if "github-token" in (st.get("with") or {})})
        named = re.search(r"\bGH_AW_GITHUB_TOKEN\b", text) is not None
        report(job is not None and tokens == ["${{ secrets.GITHUB_TOKEN }}"] and not named,
               f"W3     {jid}: github-token {tokens} (wanted ['${{{{ secrets.GITHUB_TOKEN }}}}']), names"
               f" GH_AW_GITHUB_TOKEN: {named}" + ("" if job is not None else " (no such job)"))


def gh_aw_stand_ins(lock):
    """The stand-ins of the job runner for each of gh-aw's jobs of LOCK, each job but pre_activation and the plain jobs:
    each succeeds, and detection accepts the agent's output."""
    stand_ins = {j: {"result": "success", "outputs": {}} for j in lock.get("jobs") or {}
                 if j not in PLAIN_JOBS and j != "pre_activation"}
    stand_ins["detection"] = {"result": "success", "outputs": {"detection_success": "true"}}
    return stand_ins


def with_needs(lock, wanted):
    """The jobs WANTED of LOCK that it has, with each job that they need, itself or through another job, but
    pre_activation, however the compile orders them."""
    jobs, todo = set(), list(wanted)
    while todo:
        jid = todo.pop()
        if jid not in jobs and jid != "pre_activation" and jid in (lock.get("jobs") or {}):
            jobs.add(jid)
            todo += needs_of(lock["jobs"][jid])
    return sorted(jobs)


def check_w4(report, review):
    """W4, k2 (k), the job graph of review.lock.yml: with pre_activation's output act false, on each event, only
    pre_activation runs and no gh call is made. With act true and the task answer, activation, withdraw and the agent
    run, and withdraw makes no call that writes but its label calls."""
    if review_missing(report, "W4", review, ("lock",)):
        return
    for event in REVIEW_EVENTS:
        ran, run = walk_review(review, review_context(event), STOPPED)
        report(ran == ["pre_activation"] and not run["calls"],
               f"W4     act false on {event}: jobs that run {ran} (wanted pre_activation alone), gh calls"
               f" {len(run['calls'])} (wanted none)")
    # Activation, withdraw and the agent, with each job that they need, on issue 7, which carries waits-on-author.
    lock = review["lock"]
    pre = {"result": "success", "outputs": dict(resolved("answer", "issue", 7), activated="true")}
    wanted = ("activation", "withdraw", "agent")
    run = run_jobs(lock, review_context("issue_comment"), jobs=with_needs(lock, wanted), given={"pre_activation": pre},
                   stand_ins=gh_aw_stand_ins(lock), labels={7: ["waits-on-author"]})
    ended = results(run, *wanted)
    written = [(c["method"], c["endpoint"]) for c in writes((run["jobs"].get("withdraw") or {}).get("calls", []))
               if not LABEL_CALL_RE.match(c["endpoint"])]
    report(set(ended.values()) == {"success"} and not written and not run["artifacts"],
           f"W4     act true, task answer, on issue_comment: {ended} (wanted each success), withdraw's calls that"
           f" write but its label calls {written} (wanted none), artifacts {len(run['artifacts'])} (wanted none)")


def check_w5(report, review):
    """W5, k1 (11): the jobs of review.lock.yml that have an environment are withdraw and verdict, each with post, and
    none of them holds id-token: write; review.md sets no safe-outputs.environment."""
    if review_missing(report, "W5", review, ("front", "lock")):
        return
    jobs = review["lock"].get("jobs") or {}
    envs = {j: job["environment"] if isinstance(job["environment"], str) else (job["environment"] or {}).get("name")
            for j, job in jobs.items() if job.get("environment") is not None}
    id_tokens = sorted(j for j in envs if holds_write(jobs[j].get("permissions"), "id-token"))
    safe_env = (review["front"].get("safe-outputs") or {}).get("environment")
    report(envs == {"withdraw": "post", "verdict": "post"} and not id_tokens and safe_env is None,
           f"W5     jobs with an environment {envs} (wanted withdraw and verdict, each post), of them with id-token:"
           f" write {id_tokens} (wanted none), safe-outputs.environment {safe_env!r} (wanted none)")


def check_w6(report, review):
    """W6, k1 (12), in review.lock.yml: verdict needs detection and withdraw, draft needs pre_activation, agent and
    detection, and the `if:` of each holds gh-aw's detection condition; withdraw needs no job that runs after activation
    and its `if:` holds no detection condition; each of the three has timeout-minutes 10; the agent needs withdraw."""
    if review_missing(report, "W6", review, ("lock",)):
        return
    jobs = review["lock"].get("jobs") or {}
    for jid, want_needs, guarded in (("verdict", {"detection", "withdraw"}, True),
                                     ("draft", {"pre_activation", "agent", "detection"}, True),
                                     ("withdraw", set(), False)):
        job = jobs.get(jid) or {}
        needs, cond = set(needs_of(job)), re.sub(r"\s+", " ", str(job.get("if") or ""))
        held = [c for c in DETECTION_CONDITIONS if c in cond]
        after = sorted(needs & set(AFTER_ACTIVATION)) if jid == "withdraw" else []
        ok = (want_needs <= needs and not after and (held == list(DETECTION_CONDITIONS) if guarded
                                                       else "needs.detection" not in cond)
              and job.get("timeout-minutes") == 10)
        wanted = (f"needs {sorted(want_needs)} among them and gh-aw's detection condition" if guarded
                  else "needs no job that runs after activation, and no detection condition")
        report(ok, f"W6     {jid}: needs {sorted(needs)}, if {job.get('if')!r}, timeout-minutes"
                   f" {job.get('timeout-minutes')!r} (wanted {wanted}, and timeout-minutes 10)")
    agent_needs = sorted(needs_of(jobs.get("agent") or {}))
    report("withdraw" in agent_needs, f"W6     agent: needs {agent_needs} (wanted withdraw among them)")


def pull_fetches(st):
    """What the `run:` of the step ST holds that fetches a pull request's ref or head: each refs/pull/ and `gh pr
    checkout` that it names, and each of its lines that fetches, clones or pulls with git where the line, or a value of
    the step's env, names a head or a pull request."""
    run = str(st.get("run") or "")
    env = " ".join(str(v) for v in (st.get("env") or {}).values())
    return PR_REF_RE.findall(run) + [line.strip() for line in GIT_FETCH_RE.findall(run)
                                     if HEAD_RE.search(line) or HEAD_RE.search(env)]


def check_w7(report, review, reply):
    """W7: the conditions of the waiver of CI rule 9 under which review.lock.yml sets no `cache-mode` at its top, for
    which gh-aw v1.4.8's frontmatter has no key; REPLY is issue-reply.yml. One line for each, which names the condition
    of the waiver by its number. issue-reply.yml sets `cache-mode: none` at its top. Condition 2: no actions/checkout
    step has a ref or a repository input; no `run:` fetches a pull request's ref or head (pull_fetches); the agent job
    sets `cache-mode: read`. Condition 3: the engine of detection starts from one `run:` step, the file names no
    variable of the Actions cache service, and no step of detection writes GITHUB_ENV, by name or with
    core.exportVariable. Condition 4: no step uses a cache action, and each setup action is actions/setup-node with
    package-manager-cache false and no cache input. Condition 6: no actions/download-artifact step has a run-id,
    repository or github-token input. Condition 7: the agent's engine runs with --permission-mode dontAsk and one
    --allowed-tools list whose Bash entries are exactly AGENT_BASH, so that it can run no file."""
    if review_missing(report, "W7", review, ("lock",)):
        return
    jobs = review["lock"].get("jobs") or {}
    steps = [(jid, st) for jid, job in jobs.items() for st in job.get("steps") or []]

    def action(st):
        return str(st.get("uses") or "").split("@", 1)[0]

    def condition(ok, what, found):
        report(ok, f"W7     {what} (found: {found})")

    mode = reply.get("cache-mode", "<none>") if isinstance(reply, dict) else f"<no {ISSUE_REPLY}>"
    condition(mode == "none", f"{ISSUE_REPLY} sets cache-mode none at its top", repr(mode))
    found = [f"{jid} {field}" for jid, st in steps if action(st) == "actions/checkout"
             for field in ("ref", "repository") if field in (st.get("with") or {})]
    condition(not found, "condition 2, checkout: no actions/checkout step has a ref or a repository input", found)
    found = [f"{jid} {st.get('name') or 'run'}: {hit!r}" for jid, st in steps for hit in pull_fetches(st)]
    condition(not found, "condition 2, fetch: no run: step names refs/pull/ or `gh pr checkout`, or fetches with git"
              " on a line or with an env value that names a head or a pull request", found)
    mode = (jobs.get("agent") or {}).get("cache-mode", "<none>")
    condition(mode == "read", "condition 2, agent: the agent job sets cache-mode read", repr(mode))
    detection = (jobs.get("detection") or {}).get("steps") or []
    engines = [st.get("name") for st in detection if re.search(r"\bawf --config\b", str(st.get("run") or ""))]
    found = [f"the file: {name}" for name in CACHE_SERVICE_NAMES if name in review["lock_text"]]
    found += [f"{st.get('name') or action(st)}: {name}" for st in detection for name in ("GITHUB_ENV", "exportVariable")
              if name in json.dumps(st)]
    condition(len(engines) == 1 and not found,
              f"condition 3: the engine of detection starts from one run: step, the file names none of"
              f" {', '.join(CACHE_SERVICE_NAMES)}, and no step of detection writes GITHUB_ENV",
              f"run: steps of detection that start the engine {engines}, names {found}")
    found = [f"{jid} {action(st)}" for jid, st in steps if _cache_step_kind(str(st.get("uses") or ""))]
    setups = [(jid, action(st), {k: v for k, v in (st.get("with") or {}).items() if "cache" in k})
              for jid, st in steps if action(st).startswith("actions/setup-")]
    condition(not found and all(a == "actions/setup-node" and w == {"package-manager-cache": False}
                                for _, a, w in setups),
              "condition 4: no step uses actions/cache, actions/cache/restore, actions/cache/save, and each setup"
              " action is actions/setup-node with package-manager-cache false and no cache input",
              f"cache actions {found}, setup actions with their cache inputs {setups}")
    found = [f"{jid} {field}" for jid, st in steps if action(st) == DOWNLOAD_ACTION
             for field in ("run-id", "repository", "github-token") if field in (st.get("with") or {})]
    condition(not found, "condition 6: no actions/download-artifact step has a run-id, repository or github-token"
              " input", found)
    runs = [str(st.get("run") or "") for st in (jobs.get("agent") or {}).get("steps") or []
            if "--allowed-tools" in str(st.get("run") or "")]
    lists = [m for run in runs for m in re.findall(r"--allowed-tools '\\''([^']*)'\\''", run)]
    bash = sorted(e for e in lists[0].split(",") if e == "Bash" or e.startswith("Bash(")) if len(lists) == 1 else None
    modes = [m for run in runs for m in re.findall(r"--permission-mode (\S+)|--dangerously-skip-permissions", run)]
    condition(bash == sorted(f"Bash({c})" for c in AGENT_BASH) and modes == ["dontAsk"],
              "condition 7: the agent's engine runs with --permission-mode dontAsk and allows exactly the Bash commands"
              f" {', '.join(AGENT_BASH)}", f"{len(lists)} --allowed-tools lists with the Bash entries {bash},"
              f" permission modes {modes}")


# R1 to R22: the step "Resolve the item" of pre_activation in review.lock.yml, to which the rows give WORKFLOW_TOKEN as
# github.token; R16 reads that each gh call carries it. The lists that the step reads: the open pull requests, as the
# step names them, and the runs of issue-reply.yml, without the query of the step's read, by which the stand-in gh
# filters them.
OPEN_PULLS = f"repos/{REPO}/pulls?state=open&per_page=100"
REPLY_RUNS = f"repos/{REPO}/actions/workflows/issue-reply.yml/runs"
# The outputs of the step when the run acts on nothing.
STOPPED = {"act": "false", "task": "", "kind": "", "number": "", "head": ""}
# The ref of a run that acts: the branch main of this repository.
MAIN_REF = "refs/heads/main"

# F1 and F2, the permission of an account on this repository: `gh api
# repos/theorem-labs/rocq-linux-process-semantics/collaborators/<login>/permission` for octocat, cbarraford,
# Robertboy18 and sjawhar, and (F2) for sjawhar-agent%5Bbot%5D, trimmed to permission, which the step reads, and
# role_name. The collaborators of this repository (`gh api --paginate
# 'repos/theorem-labs/rocq-linux-process-semantics/collaborators?per_page=100'`) hold no role write or maintain, so the
# entries of a-writer and a-maintainer are that shape with the values that GitHub documents ("Get repository
# permissions for a user" in its REST docs): the permission write for the role write, and for the role maintain the
# permission write too.
RESOLVE_PERMISSIONS = {
    "octocat": {"permission": "read", "role_name": "read"},
    "cbarraford": {"permission": "read", "role_name": "read"},
    "Robertboy18": {"permission": "read", "role_name": "read"},
    "sjawhar": {"permission": "admin", "role_name": "admin"},
    "a-writer": {"permission": "write", "role_name": "write"},
    "a-maintainer": {"permission": "write", "role_name": "maintain"},
    "sjawhar-agent[bot]": {"permission": "none", "role_name": ""},
}
# F3, the open pull requests of this repository: `gh api --paginate
# 'repos/theorem-labs/rocq-linux-process-semantics/pulls?state=open&per_page=100'`, trimmed to number, state, user
# (login, type), head (sha, ref, repo.full_name) and base.ref. Each is of a GitHub App and from a branch of this
# repository.
F3_OPEN_PULLS = [
    {"number": number, "state": "open", "user": {"login": login, "type": "Bot"},
     "head": {"sha": sha, "ref": ref, "repo": {"full_name": REPO}}, "base": {"ref": base}}
    for number, login, sha, ref, base in (
        (187, "legion-implementer[bot]", "85f7488f92084d9c306f4f1166c52dde2754e74c", "legion/OSSV-1268", "main"),
        (130, "sjawhar-agent[bot]", "ec09d35fd2a2452b42bc6b2e267af6406e895014", "procs/clone3-sizes",
         "procstate-migration"),
        (122, "sjawhar-agent[bot]", "2fc8a8e681e38bec6d703a4b1f30afefb946ed81", "ns-clone-cgroup-scope",
         "procstate-migration"),
        (113, "sjawhar-agent[bot]", "47a1226e0ff0e68fb9b1e866555d849f6a870d86", "ns-fix-decimal",
         "procstate-migration"),
        (78, "sjawhar-agent[bot]", "3ba923fc76199e573d7592b3724acb5d2eb68783", "c1c-monitor-wait", "c1b-monitor"),
        (76, "sjawhar-agent[bot]", "e1cf29c394a051c557083c13c62e48ab797c8a3a", "revision/stack-vma",
         "revision/all-fixes"),
        (74, "sjawhar-agent[bot]", "f5b9e14b94f514f688e08ba6664579d44630c634", "c1b-monitor", "c1-extensions"),
        (68, "sjawhar-agent[bot]", "ff93722ab295dd74bdc4666008d86ccccf5f5a69", "ns-child-model", "main"),
        (66, "sjawhar-agent[bot]", "f981ca6eca67d508fa7ca7b4c257d8b5517226eb", "procs/forkwait-symexec",
         "procs/forkwait-pathfinder"),
        (62, "sjawhar-agent[bot]", "626e24b66b9fced3ad014681a4da4d07916ebf22", "procs/forkwait-pathfinder", "main"),
        (58, "sjawhar-agent[bot]", "f6769f06f1ba401b7bb8fe7b40ab1a9915c961e1", "c1-extensions", "main"),
        (36, "sjawhar-agent[bot]", "61c8bfc92f75ee2900743c8c47cc323b74f98e1b", "abort-second-path", "pin/f1006fe8"),
    )
]
# The open pull request of a fork's head, whose run F6 is: `gh api --paginate
# 'repos/theorem-labs/oss-verify/pulls?state=all&head=cbarraford:odin/add-thornode&per_page=100'`, trimmed as F3. It is
# a pull request of oss-verify; in the rows it is an outside pull request of this repository.
FORK_PULL = {"number": 59, "state": "open", "user": {"login": "cbarraford", "type": "User"},
             "head": {"sha": "246f1ef33a0303862f9768e13f4a124fc5972159", "ref": "odin/add-thornode",
                      "repo": {"full_name": "cbarraford/oss-verify"}},
             "base": {"ref": "main"}}
FORK_HEAD = FORK_PULL["head"]["sha"]
# k2 (ae) and (ag), an export pull request of the publisher App, of which the list above holds none: F3's shape with
# pull request 200 into main from this repository's branch release/v1.2.3, opened by theorem-publisher[bot] (type Bot),
# at a stand-in head commit.
RELEASE_PULL = {"number": 200, "state": "open", "user": {"login": "theorem-publisher[bot]", "type": "Bot"},
                "head": {"sha": "e" * 40, "ref": "release/v1.2.3", "repo": {"full_name": REPO}},
                "base": {"ref": "main"}}
# F4, one pull request: `gh api repos/theorem-labs/rocq-linux-process-semantics/pulls/68`, trimmed to number, base.ref
# and head (sha, ref and repo.full_name), which the step reads. Pull requests 59 and 200 are that shape with the head of
# FORK_PULL and of RELEASE_PULL.
F4_PULLS = {
    68: {"number": 68, "base": {"ref": "main"},
         "head": {"sha": "ff93722ab295dd74bdc4666008d86ccccf5f5a69", "ref": "ns-child-model",
                  "repo": {"full_name": REPO}}},
    59: {"number": 59, "head": FORK_PULL["head"], "base": {"ref": "main"}},
    200: {"number": 200, "head": RELEASE_PULL["head"], "base": {"ref": "main"}},
}
# F6, a run of a fork's pull request that lists no pull request: `gh api
# repos/theorem-labs/oss-verify/actions/runs/44245928666`, trimmed to id, event, head_sha, head_branch,
# head_repository.full_name and pull_requests. In the rows it is a run of this repository's CI.
F6_FORK_RUN = {"id": 44245928666, "event": "pull_request", "head_sha": FORK_HEAD, "head_branch": "odin/add-thornode",
               "head_repository": {"full_name": "cbarraford/oss-verify"}, "pull_requests": []}
# And a run of CI on a push to main: `gh api
# 'repos/theorem-labs/rocq-linux-process-semantics/actions/runs?event=push&branch=main&per_page=1'`, trimmed the same
# way.
F6_PUSH_RUN = {"id": 48379197718, "event": "push", "head_sha": "1f75be806829420651c007d13be3b3b68d373b54",
               "head_branch": "main", "head_repository": {"full_name": REPO}, "pull_requests": []}
# F7, an issue and a pull request as issues: `gh api repos/theorem-labs/rocq-linux-process-semantics/issues/<n>` for 7,
# 125 and 68, trimmed to number, state, user (login, type) and the key pull_request, whose presence the step reads.
# Issue 7 is an outside issue and closed; the rows that need an open outside issue take it with the state open. Pull
# requests 59 and 200 as issues are the shape of 68 with the values of FORK_PULL and of RELEASE_PULL.
F7_ISSUE_7 = {"number": 7, "state": "closed", "user": {"login": "Robertboy18", "type": "User"}}
F7_ISSUE_125 = {"number": 125, "state": "open", "user": {"login": "sjawhar-agent[bot]", "type": "Bot"}}
F7_PULL_68 = {"number": 68, "state": "open", "user": {"login": "sjawhar-agent[bot]", "type": "Bot"},
              "pull_request": {"url": f"https://api.github.com/repos/{REPO}/pulls/68"}}
OPEN_ISSUE_7 = dict(F7_ISSUE_7, state="open")
PULL_59 = {"number": 59, "state": "open", "user": FORK_PULL["user"],
           "pull_request": {"url": f"https://api.github.com/repos/{REPO}/pulls/59"}}
PULL_200 = {"number": 200, "state": "open", "user": RELEASE_PULL["user"],
            "pull_request": {"url": f"https://api.github.com/repos/{REPO}/pulls/200"}}
# F8, a comment that gh-aw posted: `gh api 'repos/github/gh-aw/issues/comments?sort=created&direction=desc&per_page=100'
# --jq '[.[] | select(.user.login == "github-actions[bot]")]'` gave 94 comments of github-actions[bot], not filtered by
# a marker: 70 hold `<!-- gh-aw-agentic-workflow:`, 59 `<!-- gh-aw-execution:` (each of the 59 holds both) and 2
# `<!-- gh-aw-workflow-id:`. This is the newest of them, whose visible footer says gh-aw generated it, trimmed to id,
# user (login, type) and its whole body.
F8_COMMENT = {
    "id": 7583424513,
    "user": {"login": "github-actions[bot]", "type": "Bot"},
    "body": (
        "🚫 **Not planned:** it used all of its attempts.\n"
        "\n"
        "<!-- gh-aw-work-queue:2d839400e17aef6be95952a99ecc18a8004716cc8caea00a1bdcdb778ea07308:cancelled -->\n"
        "\n"
        "> Generated by [Work Queue Dispatcher (daily)]"
        "(https://github.com/github/gh-aw/actions/runs/48528397555/attempts/1)\n"
        "\n"
        "<!-- gh-aw-agentic-workflow: Work Queue Dispatcher (daily), id: 48528397555, workflow_id: wq-daily, run:"
        " https://github.com/github/gh-aw/actions/runs/48528397555 -->\n"
        "\n"
        "<!-- gh-aw-execution: {\"version\":1,\"repo_id\":\"1036865607\",\"repository\":\"github/gh-aw\","
        "\"aw_workflow_id\":\"wq-daily\",\"run_id\":\"48528397555\",\"run_attempt\":\"1\","
        "\"run_url\":\"https://github.com/github/gh-aw/actions/runs/48528397555\","
        "\"publishing_job\":{\"key\":\"dispatch\",\"check_run_id\":\"149089090994\"}} -->"
    ),
}
# The comments of issue 7: `gh api --paginate
# 'repos/theorem-labs/rocq-linux-process-semantics/issues/7/comments?per_page=100'`, trimmed as F8, with each body cut
# to its first line; neither whole body holds a marker of gh-aw. They are of GitHub Apps but github-actions[bot].
ISSUE_7_COMMENTS = [
    {"id": 6392845123, "user": {"login": "oss-verify[bot]", "type": "Bot"},
     "body": "Thank you. We compared the nine items with the code at `eef1659`. All nine are correct. `SCOPE.md` does"
             " not list them. `SCOPE.md` line 46 covers only a part of the item about child processes."},
    {"id": 6405420405, "user": {"login": "sjawhar-agent[bot]", "type": "Bot"},
     "body": "A pull request is open: theorem-labs/rocq-linux-process-semantics#12, \"SCOPE.md: the nine model limits"
             " that only source comments stated\"."},
]
# The comment that issue-reply.yml posts: F8's shape with I1's reply as its body, which holds neither marker. And an
# approved reply that holds both markers, which issue-reply.yml posts byte for byte as well.
PLAIN_REPLY = {"id": 7600000001, "user": {"login": "github-actions[bot]", "type": "Bot"}, "body": I1_REPLY}
MARKED_REPLY = {"id": 7600000002, "user": {"login": "github-actions[bot]", "type": "Bot"},
                "body": "Thanks. The review marks each of its own comments with `<!-- gh-aw-agentic-workflow:` and"
                        " `<!-- gh-aw-execution:`, and this reply only quotes them."}
# The issues of the runs of issue-reply.yml that each case has unless it says otherwise, each a successful
# workflow_dispatch run on main: issues but 7, one of whose numbers starts with 7.
OTHER_REPLIES = (8, 70)


def reply_run(number, event="workflow_dispatch", branch="main", title=None):
    """A successful run of issue-reply.yml titled TITLE, by default `reply #<NUMBER>`, of the event EVENT, whose head
    branch is BRANCH: the shape of a run of `gh api
    'repos/theorem-labs/rocq-linux-process-semantics/actions/workflows/ci.yml/runs?status=success&per_page=1'`, trimmed
    to display_title, which the step reads, and to status, conclusion, event and head_branch, by which GitHub filters
    the list, with the run-name of issue-reply.yml as display_title. The head branch of a pull request's run is the
    branch of the pull request, in a fork too."""
    return {"display_title": title or f"reply #{number}", "status": "completed", "conclusion": "success",
            "event": event, "head_branch": branch}


def reply_runs(*runs):
    """The list of the runs RUNS of issue-reply.yml, each a run of reply_run, or the number of an issue, which stands
    for its successful workflow_dispatch run on main: the shape of the read that reply_run names, trimmed to total_count
    and to each run."""
    listed = [run if isinstance(run, dict) else reply_run(run) for run in runs]
    return {"total_count": len(listed), "workflow_runs": listed}


def run_event(run):
    """The payload of a workflow_run event whose workflow_run is RUN, the run object of F6 (F10)."""
    return {"action": "completed", "workflow_run": run}


def start_run(title, conclusion="success"):
    """The run object of a run of review-start.yml with the title TITLE: a run on workflow_run, of main's head."""
    return {"id": 5151, "event": "workflow_run", "conclusion": conclusion, "display_title": str(title),
            "head_sha": "d" * 40, "head_branch": "main", "path": f".github/workflows/{REVIEW_START}",
            "repository": {"id": REPO_ID, "full_name": REPO, "fork": False}, "head_repository": {"full_name": REPO}}


def dispatch_event(number, ref=MAIN_REF):
    """The payload of a workflow_dispatch event with the input NUMBER on REF: GitHub's documented shape ("Events that
    trigger workflows"), which adds only inputs and ref (F10)."""
    return {"inputs": {"number": str(number)}, "ref": ref}


def opened_event(issue):
    """The payload of an issues event that opened ISSUE, the REST object of F7 (F10)."""
    return {"action": "opened", "issue": issue}


def comment_event(item, login, kind="User"):
    """The payload of an issue_comment event on ITEM, the REST object of F7: a comment of F8's shape by LOGIN, an
    account of the type KIND (F10)."""
    return {"action": "created", "issue": item,
            "comment": {"id": 7600000100, "user": {"login": login, "type": kind},
                        "body": "Is there news on this?"}}


def resolve_api(pulls=(), items=(), comments=(), runs=OTHER_REPLIES):
    """The stand-in gh's answers for the step: the permission of each account of RESOLVE_PERMISSIONS; the open pull
    requests PULLS; each issue or pull request of ITEMS as issues/<n>, a pull request also as pulls/<n> (F4) and an
    issue with the comments COMMENTS; and the runs RUNS of issue-reply.yml (reply_runs), of which the stand-in gh
    answers those that match the query of the step's read."""
    api = {f"repos/{REPO}/collaborators/{login}/permission": answer for login, answer in RESOLVE_PERMISSIONS.items()}
    api[OPEN_PULLS] = list(pulls)
    for item in items:
        number = item["number"]
        api[f"repos/{REPO}/issues/{number}"] = item
        if "pull_request" in item:
            api[f"repos/{REPO}/pulls/{number}"] = F4_PULLS[number]
        else:
            api[f"repos/{REPO}/issues/{number}/comments?per_page=100"] = list(comments)
    api[REPLY_RUNS] = reply_runs(*runs)
    return api


def resolve_step(review):
    """The step with the id resolve of pre_activation in review.lock.yml."""
    pre = (review["lock"].get("jobs") or {}).get("pre_activation") or {}
    step = next((s for s in pre.get("steps") or [] if s.get("id") == "resolve"), None)
    assert step is not None, f"pre_activation of {REVIEW_LOCK} has no step with the id resolve"
    return step


def run_resolve(review, event, payload, api, actor="octocat", ref=MAIN_REF):
    """Run the step that resolves the item, as the job runner runs pre_activation of review.lock.yml with that step
    alone, on the event EVENT with the payload PAYLOAD, which ACTOR started on REF, and with the stand-in gh answering
    from API. Returns {"exit", "outputs", "job", "calls", "stderr", "ctx"}: the step's exit code (None when it did not
    run) and outputs, those of RESOLVE_OUTPUTS that pre_activation exposes, each gh call, the step's stderr and the
    context of the run."""
    pre = review["lock"]["jobs"]["pre_activation"]
    ctx = {"github.event_name": event, "github.ref": ref, "github.ref_name": ref.removeprefix("refs/heads/"),
           "github.repository": REPO, "github.repository_id": REPO_ID, "github.run_id": "99", "github.actor": actor,
           "github.token": WORKFLOW_TOKEN}
    ctx.update(flatten("github.event", payload))
    if event == "workflow_dispatch":
        ctx.update(flatten("inputs", payload["inputs"]))
    run = run_jobs({"jobs": {"pre_activation": dict(pre, steps=[resolve_step(review)])}}, ctx, api=api)
    job = run["jobs"]["pre_activation"]
    step = job["steps"][0]
    return {"exit": step["exit"], "outputs": step["outputs"],
            "job": {k: job["outputs"].get(k) for k in RESOLVE_OUTPUTS}, "calls": run["calls"],
            "stderr": step["stderr"], "ctx": ctx}


def resolved(task, kind, number, head=""):
    """The outputs of the step when the run acts: act true, the task, the kind and the number of the item, and the head
    of a pull request."""
    return {"act": "true", "task": task, "kind": kind, "number": str(number), "head": head}


def show(outputs):
    """The outputs OUTPUTS of the step as one line."""
    return " ".join(f"{k}={v}" for k, v in outputs.items()) or "no output"


def report_resolve(report, row, case, got, want, more_ok=True, more=""):
    """Report ROW for CASE: the step GOT ended 0 with the outputs WANT, and MORE_OK holds, as MORE says."""
    ok = got["exit"] == 0 and got["outputs"] == want and more_ok
    line = f"{row:6} {case}: {show(got['outputs'])}, exit {got['exit']}"
    if got["exit"] != 0 or got["outputs"] != want:
        line += f" (wanted {show(want)}, exit 0)"
    if got["exit"]:
        line += f", stderr {got['stderr'].strip()[-300:]!r}"
    report(ok, line + more)


def walk_review(review, ctx, outputs, jobs=None, labels=None):
    """Run the jobs JOBS of review.lock.yml (when None, each job after pre_activation) with the job runner on the event
    of CTX, after pre_activation ends with the outputs OUTPUTS of the resolve step, standing in for gh-aw's jobs as W4
    does, the stand-in gh keeping the labels LABELS of each item (run_jobs). Returns the jobs that ran, pre_activation
    among them, and the run."""
    pre = {"result": "success", "outputs": dict(outputs, activated="true")}
    run = run_jobs(review["lock"], ctx, jobs=jobs, given={"pre_activation": pre},
                   stand_ins=gh_aw_stand_ins(review["lock"]), labels=labels)
    return sorted(j for j, r in run["jobs"].items() if r["result"] != "skipped"), run


def with_head(pull, **head):
    """The pull request PULL with the values HEAD in its head."""
    return dict(pull, head=dict(pull["head"], **head))


def by(item, login):
    """The pull request or issue ITEM with the author LOGIN, a user."""
    return dict(item, user={"login": login, "type": "User"})


def check_r1(report, review):
    """R1, k2 (l): workflow_run of a fork's head whose run lists no pull request (F6) resolves the one open pull request
    into main with that head commit, head repository and head branch: act true, task review, its number and head."""
    if review_missing(report, "R1", review, ("lock",)):
        return
    got = run_resolve(review, "workflow_run", run_event(F6_FORK_RUN), resolve_api(pulls=F3_OPEN_PULLS + [FORK_PULL]))
    report_resolve(report, "R1", "k2 (l), workflow_run of a fork's head whose run lists no pull request", got,
                   resolved("review", "pull", 59, FORK_HEAD))


def check_r2(report, review):
    """R2: workflow_run of a run of CI on push to main (F6), or of R1's run with the event push: act false."""
    if review_missing(report, "R2", review, ("lock",)):
        return
    api = resolve_api(pulls=F3_OPEN_PULLS + [FORK_PULL])
    for case, run in (("workflow_run of a run of CI on push to main", F6_PUSH_RUN),
                      ("workflow_run of R1's run with the event push", dict(F6_FORK_RUN, event="push"))):
        report_resolve(report, "R2", case, run_resolve(review, "workflow_run", run_event(run), api), STOPPED)


def check_r3(report, review):
    """R3: workflow_run of R1's run when no open pull request has its head, or two have it: act false."""
    if review_missing(report, "R3", review, ("lock",)):
        return
    for case, pulls in (("no open pull request has the run's head", F3_OPEN_PULLS),
                        ("two open pull requests have the run's head",
                         F3_OPEN_PULLS + [FORK_PULL, dict(FORK_PULL, number=60)])):
        got = run_resolve(review, "workflow_run", run_event(F6_FORK_RUN), resolve_api(pulls=pulls))
        report_resolve(report, "R3", f"workflow_run of R1's run, {case}", got, STOPPED)


def check_r4(report, review):
    """R4: workflow_run of R1's run when the one open pull request with its head commit is into another branch than
    main, or has another head repository or head branch: act false."""
    if review_missing(report, "R4", review, ("lock",)):
        return
    for case, pull in (("is into procstate-migration", dict(FORK_PULL, base={"ref": "procstate-migration"})),
                       ("has the head repository octocat/oss-verify",
                        with_head(FORK_PULL, repo={"full_name": "octocat/oss-verify"})),
                       ("has the head branch odin/add-thornode-2", with_head(FORK_PULL, ref="odin/add-thornode-2"))):
        got = run_resolve(review, "workflow_run", run_event(F6_FORK_RUN), resolve_api(pulls=F3_OPEN_PULLS + [pull]))
        report_resolve(report, "R4", f"workflow_run of R1's run, the pull request with its head commit {case}", got,
                       STOPPED)


def check_r5(report, review):
    """R5: workflow_run of an open pull request whose author has the permission read (F1): act true."""
    if review_missing(report, "R5", review, ("lock",)):
        return
    got = run_resolve(review, "workflow_run", run_event(F6_FORK_RUN),
                      resolve_api(pulls=F3_OPEN_PULLS + [by(FORK_PULL, "octocat")]))
    report_resolve(report, "R5", "workflow_run of a pull request whose author, octocat, reads read", got,
                   resolved("review", "pull", 59, FORK_HEAD))


def check_r6(report, review):
    """R6: as R5 with an author who has admin, or write for the role write or maintain: act false; and with those
    outputs, pre_activation alone of the jobs of review.lock.yml runs, and no gh call is made (W4)."""
    if review_missing(report, "R6", review, ("lock",)):
        return
    for login in ("sjawhar", "a-writer", "a-maintainer"):
        held = RESOLVE_PERMISSIONS[login]
        got = run_resolve(review, "workflow_run", run_event(F6_FORK_RUN),
                          resolve_api(pulls=F3_OPEN_PULLS + [by(FORK_PULL, login)]))
        ran, run = walk_review(review, got["ctx"], got["outputs"])
        report_resolve(report, "R6", f"workflow_run of a pull request whose author, {login}, has the permission"
                       f" {held['permission']} (role {held['role_name']})", got, STOPPED,
                       ran == ["pre_activation"] and not run["calls"],
                       f"; then jobs that run {ran} (wanted pre_activation alone), gh calls {len(run['calls'])}"
                       " (wanted none)")


def check_r7(report, review):
    """R7, k2 (j): workflow_dispatch that sjawhar, an admin, starts for pull request 59, whose author, cbarraford, reads
    read: act true for that pull request with its head now, and the compiled `if:` of activation holds."""
    if review_missing(report, "R7", review, ("lock",)):
        return
    got = run_resolve(review, "workflow_dispatch", dispatch_event(59), resolve_api(items=[PULL_59]), actor="sjawhar")
    ran, _ = walk_review(review, got["ctx"], got["outputs"], jobs=["activation"])
    report_resolve(report, "R7", "k2 (j), workflow_dispatch that sjawhar (admin) starts for pull request 59, whose"
                   " author cbarraford reads read", got, resolved("review", "pull", 59, FORK_HEAD), "activation" in ran,
                   f"; then activation runs: {'activation' in ran} (wanted True)")


def check_r8(report, review):
    """R8, k2 (k), in two forms: a run for an item whose author, a-writer, reads write. The pull request form:
    workflow_dispatch that octocat, who reads read, starts for pull request 59. The issue form: issue 7, whose first
    reply posted, so that the author's permission alone stops the run, on issue_comment by a-writer and on
    workflow_dispatch that octocat starts. Each: act false; and with those outputs no job after pre_activation runs, no
    gh call is made, a label call included, and no artifact is uploaded."""
    if review_missing(report, "R8", review, ("lock",)):
        return
    issue = by(OPEN_ISSUE_7, "a-writer")
    issue_api = resolve_api(items=[issue], comments=GH_AW_ONLY + [PLAIN_REPLY])
    for case, event, payload, api, actor in (
            ("the pull request form, workflow_dispatch that octocat (read) starts for pull request 59",
             "workflow_dispatch", dispatch_event(59), resolve_api(items=[by(PULL_59, "a-writer")]), "octocat"),
            ("the issue form, issue_comment by a-writer on issue 7 (first reply posted)", "issue_comment",
             comment_event(issue, "a-writer"), issue_api, "a-writer"),
            ("the issue form, workflow_dispatch that octocat (read) starts for issue 7 (first reply posted)",
             "workflow_dispatch", dispatch_event(7), issue_api, "octocat"),
    ):
        got = run_resolve(review, event, payload, api, actor=actor)
        ran, run = walk_review(review, got["ctx"], got["outputs"])
        report_resolve(report, "R8", f"k2 (k), {case}, whose author a-writer reads write", got, STOPPED,
                       ran == ["pre_activation"] and not run["calls"] and not run["artifacts"],
                       f"; then jobs that run {ran} (wanted pre_activation alone), gh calls {len(run['calls'])}"
                       f" (wanted none), artifacts {len(run['artifacts'])} (wanted none)")


def check_r9(report, review):
    """R9: the author is sjawhar-agent[bot], a GitHub App (type Bot, permission none, F2): workflow_dispatch of its pull
    request 68, or issues of its issue 125 opened: act false."""
    if review_missing(report, "R9", review, ("lock",)):
        return
    for case, event, payload, item in (
            ("workflow_dispatch of pull request 68 of sjawhar-agent[bot]", "workflow_dispatch", dispatch_event(68),
             F7_PULL_68),
            ("issues, issue 125 of sjawhar-agent[bot] opened", "issues", opened_event(F7_ISSUE_125), F7_ISSUE_125)):
        got = run_resolve(review, event, payload, resolve_api(items=[item]), actor="sjawhar")
        report_resolve(report, "R9", case, got, STOPPED)


def check_r10(report, review):
    """R10: issue_comment by cbarraford on his open outside pull request 59: act true, task answer, and its head."""
    if review_missing(report, "R10", review, ("lock",)):
        return
    got = run_resolve(review, "issue_comment", comment_event(PULL_59, "cbarraford"), resolve_api(items=[PULL_59]),
                      actor="cbarraford")
    report_resolve(report, "R10", "issue_comment by cbarraford on his open pull request 59", got,
                   resolved("answer", "pull", 59, FORK_HEAD))


def check_r11(report, review):
    """R11: issue_comment on cbarraford's pull request 59 by another account or by an App, or by an App on its own pull
    request 68: act false."""
    if review_missing(report, "R11", review, ("lock",)):
        return
    for case, item, login, kind in (
            ("by octocat on cbarraford's pull request 59", PULL_59, "octocat", "User"),
            ("by sjawhar-agent[bot] on cbarraford's pull request 59", PULL_59, "sjawhar-agent[bot]", "Bot"),
            ("by sjawhar-agent[bot] on its own pull request 68", F7_PULL_68, "sjawhar-agent[bot]", "Bot")):
        got = run_resolve(review, "issue_comment", comment_event(item, login, kind), resolve_api(items=[item]),
                          actor=login)
        report_resolve(report, "R11", f"issue_comment {case}", got, STOPPED)


def check_r12(report, review):
    """R12: issue_comment by the author on his closed issue 7 (F7), whose first reply posted, or on his closed pull
    request 59: act false."""
    if review_missing(report, "R12", review, ("lock",)):
        return
    for case, item, login in (("by Robertboy18 on his closed issue 7", F7_ISSUE_7, "Robertboy18"),
                              ("by cbarraford on his closed pull request 59", dict(PULL_59, state="closed"),
                               "cbarraford")):
        api = resolve_api(items=[item], comments=ISSUE_7_COMMENTS + [F8_COMMENT, PLAIN_REPLY])
        got = run_resolve(review, "issue_comment", comment_event(item, login), api, actor=login)
        report_resolve(report, "R12", f"issue_comment {case}", got, STOPPED)


# k2 (ab): the comments of open outside issue 7 whose only comment of github-actions[bot] is gh-aw's (F8, with both
# markers).
GH_AW_ONLY = ISSUE_7_COMMENTS + [F8_COMMENT]


def check_r13(report, review):
    """R13, k2 (ab) and (ad): issue_comment by Robertboy18 on his open outside issue 7, whose only comment of
    github-actions[bot] is gh-aw's, with both markers, and no run of issue-reply.yml titled `reply #7` succeeded: act
    false; with also a comment of github-actions[bot] that holds neither marker, and no such run: act true."""
    if review_missing(report, "R13", review, ("lock",)):
        return
    for case, comments, want in (
            ("k2 (ab), issue_comment by Robertboy18 on his open issue 7, whose only comment of github-actions[bot] is"
             " gh-aw's (F8, both markers), and no successful run `reply #7`", GH_AW_ONLY, STOPPED),
            ("k2 (ad), as k2 (ab) with also a comment of github-actions[bot] that holds neither marker, and no such"
             " run", GH_AW_ONLY + [PLAIN_REPLY], resolved("answer", "issue", 7))):
        got = run_resolve(review, "issue_comment", comment_event(OPEN_ISSUE_7, "Robertboy18"),
                          resolve_api(items=[OPEN_ISSUE_7], comments=comments), actor="Robertboy18")
        report_resolve(report, "R13", case, got, want)


def check_r14(report, review):
    """R14: issues of Robertboy18's issue 7 opened: act true, task draft, kind issue, no head. workflow_dispatch of that
    issue: task draft before its first reply posted, task answer after it, whether a comment that holds neither marker
    or a successful run `reply #7` shows it."""
    if review_missing(report, "R14", review, ("lock",)):
        return
    issue = [OPEN_ISSUE_7]
    for case, event, payload, api, want in (
            ("issues, Robertboy18's issue 7 opened", "issues", opened_event(OPEN_ISSUE_7),
             resolve_api(items=issue, comments=GH_AW_ONLY), "draft"),
            ("workflow_dispatch of issue 7 before its first reply posted", "workflow_dispatch", dispatch_event(7),
             resolve_api(items=issue, comments=GH_AW_ONLY), "draft"),
            ("workflow_dispatch of issue 7 with a reply that holds neither marker", "workflow_dispatch",
             dispatch_event(7), resolve_api(items=issue, comments=GH_AW_ONLY + [PLAIN_REPLY]), "answer"),
            ("workflow_dispatch of issue 7 with a reply that holds both markers and its run `reply #7`",
             "workflow_dispatch", dispatch_event(7),
             resolve_api(items=issue, comments=GH_AW_ONLY + [MARKED_REPLY], runs=OTHER_REPLIES + (7,)), "answer")):
        got = run_resolve(review, event, payload, api, actor="Robertboy18" if event == "issues" else "sjawhar")
        report_resolve(report, "R14", case, got, resolved(want, "issue", 7))


def check_r15(report, review):
    """R15: R7's workflow_dispatch on refs/heads/MAIN, or on refs/heads/legion/OSSV-1268.facts: act false."""
    if review_missing(report, "R15", review, ("lock",)):
        return
    for ref in ("refs/heads/MAIN", "refs/heads/legion/OSSV-1268.facts"):
        got = run_resolve(review, "workflow_dispatch", dispatch_event(59, ref), resolve_api(items=[PULL_59]),
                          actor="sjawhar", ref=ref)
        report_resolve(report, "R15", f"R7's workflow_dispatch with GITHUB_REF {ref}", got, STOPPED)


def check_r16(report, review):
    """R16: in each of three runs that act (R1's, R7's, and R14's workflow_dispatch of issue 7 with its run `reply
    #7`), each read of the step, failing in turn, ends it non-zero with no output act true. Its outputs are exactly
    act, task, kind, number and head, and pre_activation exposes each, in a run that acts and in one that stops (R2's).
    Each gh call carries github.token as GH_TOKEN. Its script holds no ${{ }}, and the step names no secret."""
    if review_missing(report, "R16", review, ("lock",)):
        return
    cases = (
        ("R1's workflow_run", "workflow_run", run_event(F6_FORK_RUN), resolve_api(pulls=F3_OPEN_PULLS + [FORK_PULL]),
         "octocat"),
        ("R7's workflow_dispatch", "workflow_dispatch", dispatch_event(59), resolve_api(items=[PULL_59]), "sjawhar"),
        ("R14's workflow_dispatch of issue 7 with its run `reply #7`", "workflow_dispatch", dispatch_event(7),
         resolve_api(items=[OPEN_ISSUE_7], comments=GH_AW_ONLY + [MARKED_REPLY], runs=OTHER_REPLIES + (7,)), "sjawhar"),
    )
    tokens, acting = set(), None
    for case, event, payload, api, actor in cases:
        got = run_resolve(review, event, payload, api, actor=actor)
        acting = acting or got
        tokens |= {c["token"] for c in got["calls"]}
        reads = [c["endpoint"] for c in got["calls"] if c["method"] == "GET"]
        broken = []
        for endpoint in reads:
            failed = run_resolve(review, event, payload, {**api, endpoint: GH_FAIL}, actor=actor)
            broken.append((endpoint.removeprefix(f"repos/{REPO}/"), failed["exit"], failed["outputs"].get("act")))
        acts = got["exit"] == 0 and got["outputs"].get("act") == "true"
        report(acts and bool(reads) and all(e not in (0, None) and a != "true" for _, e, a in broken),
               f"R16    {case}: {show(got['outputs'])}, exit {got['exit']} (wanted act=true, exit 0); each of its reads"
               f" failing in turn gives (read, exit, act) {broken} (wanted a non-zero exit and no act=true for each)")
    report(tokens == {WORKFLOW_TOKEN},
           f"R16    GH_TOKEN of the step's gh calls: {sorted(tokens, key=str)} (wanted [{WORKFLOW_TOKEN!r}],"
           " github.token)")
    stopped = run_resolve(review, "workflow_run", run_event(F6_PUSH_RUN), resolve_api(pulls=F3_OPEN_PULLS))
    for case, got in (("R1's run, which acts", acting), ("R2's run, which stops", stopped)):
        report(sorted(got["outputs"]) == sorted(RESOLVE_OUTPUTS) and got["job"] == got["outputs"],
               f"R16    {case}: the step's outputs {sorted(got['outputs'])} (wanted {sorted(RESOLVE_OUTPUTS)}), those"
               f" of pre_activation {got['job']} (wanted the step's)")
    step = resolve_step(review)
    script, env = str(step.get("run") or ""), step.get("env") or {}
    # names_store: whether the step names the secrets context (a name that CodeQL does not take for a secret, as in T3).
    expression, names_store = "${{" in script, "secrets." in json.dumps(step)
    report(not expression and env.get("GH_TOKEN") == "${{ github.token }}" and not names_store,
           f"R16    the step's script holds an expression: {expression} (wanted False), its GH_TOKEN"
           f" {env.get('GH_TOKEN')!r} (wanted '${{{{ github.token }}}}'), it names secrets.: {names_store} (wanted"
           " False)")


def check_r17(report, review):
    """R17, k2 (ac): as k2 (ab), with also a successful workflow_dispatch run of issue-reply.yml on main, whose comment
    holds both markers, titled `reply #7`, or `reply #7 · <request_id>` when `legion gh` started it: act true. Titled
    `reply #7` and another ending (capital hex digits, 15 digits, no ` · `), it is no run of issue 7: act false."""
    if review_missing(report, "R17", review, ("lock",)):
        return
    for title, want in (("reply #7", resolved("answer", "issue", 7)),
                        (f"reply #7 · {REQUEST_ID}", resolved("answer", "issue", 7)),
                        (f"reply #7 · {REQUEST_ID.upper()}", STOPPED), (f"reply #7 · {REQUEST_ID[:-1]}", STOPPED),
                        (f"reply #7 {REQUEST_ID}", STOPPED)):
        api = resolve_api(items=[OPEN_ISSUE_7], comments=GH_AW_ONLY + [MARKED_REPLY],
                          runs=OTHER_REPLIES + (reply_run(7, title=title),))
        got = run_resolve(review, "issue_comment", comment_event(OPEN_ISSUE_7, "Robertboy18"), api,
                          actor="Robertboy18")
        report_resolve(report, "R17", f"k2 (ac), as k2 (ab) with also a successful workflow_dispatch run {title!r} on"
                       " main whose comment holds both markers", got, want)


# k2 (af): a fork's pull request from its branch release/x by an outside author, cbarraford, who reads read: FORK_PULL
# with that head branch.
FORK_RELEASE_PULL = with_head(FORK_PULL, ref="release/x")


def release_run(pull):
    """The payload of the workflow_run event of the run of CI of PULL's head: F6's run of a fork's pull request (F10)
    with the head commit, head branch and head repository of PULL, and with the repository of the run, this one, which
    the compiled `if:` of activation reads (review_context's value)."""
    head = pull["head"]
    return run_event(dict(F6_FORK_RUN, head_sha=head["sha"], head_branch=head["ref"],
                          head_repository={"full_name": head["repo"]["full_name"]},
                          repository={"id": REPO_ID, "full_name": REPO, "fork": False}))


def check_r18(report, review):
    """R18, k2 (ae) to (ag), the release rule. Pull request 200 into main from this repository's branch release/v1.2.3,
    of theorem-publisher[bot] (k2 (ae)) or of octocat, a user who reads read (k2 (ag)), on workflow_run and on
    workflow_dispatch: act false, and then pre_activation alone of the jobs of review.lock.yml runs and no gh call is
    made, a label call included. A fork's pull request 59 from its branch release/x by cbarraford, who reads read
    (k2 (af)): act true, task review, and then withdraw runs and makes its label calls, waits-on-theorem on and
    waits-on-author off."""
    if review_missing(report, "R18", review, ("lock",)):
        return
    user_pull, user_item = by(RELEASE_PULL, "octocat"), by(PULL_200, "octocat")
    for case, event, payload, api, actor in (
            ("k2 (ae), workflow_run of pull request 200 of theorem-publisher[bot] (Bot) from this repository's branch"
             " release/v1.2.3", "workflow_run", release_run(RELEASE_PULL),
             resolve_api(pulls=F3_OPEN_PULLS + [RELEASE_PULL]), "octocat"),
            ("k2 (ae), workflow_dispatch that sjawhar (admin) starts for that pull request 200", "workflow_dispatch",
             dispatch_event(200), resolve_api(items=[PULL_200]), "sjawhar"),
            ("k2 (ag), as k2 (ae) with the author octocat (User), who reads read", "workflow_run",
             release_run(user_pull), resolve_api(pulls=F3_OPEN_PULLS + [user_pull]), "octocat"),
            ("k2 (ag), workflow_dispatch that sjawhar (admin) starts for that pull request 200 of octocat",
             "workflow_dispatch", dispatch_event(200), resolve_api(items=[user_item]), "sjawhar")):
        got = run_resolve(review, event, payload, api, actor=actor)
        ran, run = walk_review(review, got["ctx"], got["outputs"])
        report_resolve(report, "R18", case, got, STOPPED, ran == ["pre_activation"] and not run["calls"],
                       f"; then jobs that run {ran} (wanted pre_activation alone), gh calls {len(run['calls'])}"
                       " (wanted none)")
    got = run_resolve(review, "workflow_run", release_run(FORK_RELEASE_PULL),
                      resolve_api(pulls=F3_OPEN_PULLS + [FORK_RELEASE_PULL]))
    ran, run = walk_review(review, got["ctx"], got["outputs"], jobs=with_needs(review["lock"], ["withdraw"]),
                           labels={59: ["waits-on-author"]})
    calls = writes((run["jobs"].get("withdraw") or {}).get("calls") or [])
    labelled = sorted((c["method"], c["endpoint"]) for c in calls if LABEL_CALL_RE.match(c["endpoint"]))
    want = [("DELETE", f"repos/{REPO}/issues/59/labels/waits-on-author"), ("POST", f"repos/{REPO}/issues/59/labels")]
    ended, after = results(run, "withdraw"), run["labels"][59]
    report_resolve(report, "R18", "k2 (af), workflow_run of a fork's pull request 59 from its branch release/x by"
                   " cbarraford (User), who reads read", got, resolved("review", "pull", 59, FORK_HEAD),
                   ended == {"withdraw": "success"} and labelled == want and after == ["waits-on-theorem"],
                   f"; then withdraw {ended['withdraw']} (wanted success), its label writes {labelled} (wanted"
                   f" {want}), the labels of 59 after it {after} (wanted ['waits-on-theorem'])")


def check_r19(report, review):
    """R19: as R17, where the one successful run of issue-reply.yml titled `reply #7` is not a workflow_dispatch run on
    main: a fork's pull request's run on pull_request, which runs the pull request's copy of the file, from the fork's
    branch main; or a workflow_dispatch run on another branch, which runs that branch's copy. Each gives act false on
    a comment of the author of issue 7, where R17's run gives act true. The stand-in gh answers the step's read with
    the runs that match its query, so a read without `event=workflow_dispatch` gets the first run, and one without
    `branch=main` the second."""
    if review_missing(report, "R19", review, ("lock",)):
        return
    for case, run in (
            ("a fork's pull request's run on pull_request, from its branch main", reply_run(7, event="pull_request")),
            ("a workflow_dispatch run on the branch patch-1", reply_run(7, branch="patch-1"))):
        api = resolve_api(items=[OPEN_ISSUE_7], comments=GH_AW_ONLY + [MARKED_REPLY], runs=OTHER_REPLIES + (run,))
        got = run_resolve(review, "issue_comment", comment_event(OPEN_ISSUE_7, "Robertboy18"), api,
                          actor="Robertboy18")
        listed = [c["endpoint"] for c in got["calls"] if c["endpoint"].split("?", 1)[0] == REPLY_RUNS]
        report_resolve(report, "R19", f"as R17, where the one successful run `reply #7` is {case}", got, STOPPED,
                       len(listed) == 1, f"; reads of the runs of {ISSUE_REPLY} {listed} (wanted one)")


# k2 (aj): F8's comment with one of gh-aw's two markers alone, each its body without the comment that holds the other.
GH_AW_MARKERS = ("<!-- gh-aw-agentic-workflow:", "<!-- gh-aw-execution:")
ONE_MARKER_REPLIES = (
    (GH_AW_MARKERS[0], dict(F8_COMMENT, id=7600000003, body=F8_COMMENT["body"].split("\n\n" + GH_AW_MARKERS[1])[0])),
    (GH_AW_MARKERS[1], dict(F8_COMMENT, id=7600000004, body=re.sub(r"\n\n<!-- gh-aw-agentic-workflow:.*?-->", "",
                                                                   F8_COMMENT["body"], flags=re.S))),
)


def check_r20(report, review):
    """R20, k2 (aj): as k2 (ab), with also a comment of github-actions[bot] that holds one of gh-aw's two markers alone,
    and no run `reply #7`, in two forms, one with `<!-- gh-aw-agentic-workflow:` alone and one with `<!--
    gh-aw-execution:` alone: act false in both, since a comment is the posted reply only when it holds neither."""
    if review_missing(report, "R20", review, ("lock",)):
        return
    for marker, comment in ONE_MARKER_REPLIES:
        held = [m for m in GH_AW_MARKERS if m in comment["body"]]
        got = run_resolve(review, "issue_comment", comment_event(OPEN_ISSUE_7, "Robertboy18"),
                          resolve_api(items=[OPEN_ISSUE_7], comments=GH_AW_ONLY + [comment]), actor="Robertboy18")
        report_resolve(report, "R20", f"k2 (aj), as k2 (ab) with also a comment of github-actions[bot] that holds"
                       f" {marker} alone, and no run `reply #7`", got, STOPPED, held == [marker],
                       f"; the markers that the comment holds {held} (wanted [{marker!r}])")


def check_r21(report, review):
    """R21: a manual review of a non-main pull request stops before activation, independently of verdict's guard."""
    if review_missing(report, "R21", review, ("lock",)):
        return
    for base, want in (("procstate-migration", STOPPED), ("main", resolved("review", "pull", 59, FORK_HEAD))):
        api = resolve_api(items=[PULL_59])
        api[f"repos/{REPO}/pulls/59"] = dict(F4_PULLS[59], base={"ref": base})
        got = run_resolve(review, "workflow_dispatch", dispatch_event(59), api, actor="sjawhar")
        ran, run = walk_review(review, got["ctx"], got["outputs"],
                               jobs=None if base != "main" else ["activation"])
        ok = (ran == ["pre_activation"] and not run["calls"] and not run["artifacts"]) if base != "main" \
            else "activation" in ran
        report_resolve(report, "R21", f"workflow_dispatch for outside pull request 59 into {base}", got, want, ok,
                       f"; then jobs {ran}, writes {len(writes(run['calls']))}, artifacts {len(run['artifacts'])}")


def check_r22(report, review):
    """R22: workflow_run of a successful run of review-start.yml acts on the CI run whose id is its title; a skipped run
    of it acts on nothing; and a title that is no id, or a failed read, fails the step."""
    if review_missing(report, "R22", review, ("lock",)):
        return
    ci, pulls = F6_FORK_RUN["id"], F3_OPEN_PULLS + [FORK_PULL]
    read = f"repos/{REPO}/actions/runs/{ci}"
    acts = resolved("review", "pull", 59, FORK_HEAD)
    for what, run, want in (("its head now", F6_FORK_RUN, acts),
                            ("an older head", dict(F6_FORK_RUN, head_sha="2" * 40), STOPPED),
                            ("the event push", dict(F6_FORK_RUN, event="push"), STOPPED)):
        api = dict(resolve_api(pulls=pulls), **{read: run})
        got = run_resolve(review, "workflow_run", run_event(start_run(ci)), api)
        ran, _ = walk_review(review, got["ctx"], got["outputs"], jobs=["activation"])
        report_resolve(report, "R22", f"a run of {REVIEW_START} for a CI run of a fork with {what}", got, want,
                       ("activation" in ran) == (want == acts), f"; then jobs {ran}")
    got = run_resolve(review, "workflow_run", run_event(start_run(ci, "skipped")), {})
    report_resolve(report, "R22", f"a skipped run of {REVIEW_START}", got, STOPPED, not got["calls"],
                   f", calls {len(got['calls'])} (wanted 0)")
    for what, title, api in (("a title that is no id", f"{ci}/../1", {}),
                             ("a failed read of the run", ci, {read: GH_FAIL})):
        got = run_resolve(review, "workflow_run", run_event(start_run(title)), dict(resolve_api(pulls=pulls), **api))
        report(got["exit"] not in (0, None) and not got["outputs"],
               f"R22    a run of {REVIEW_START} with {what}: exit {got['exit']} (wanted a failure), {show(got['outputs'])}")


# X, V, D, L and N: the plain jobs withdraw, verdict and draft of review.lock.yml, run by the job runner after
# pre_activation with each of gh-aw's jobs that they need stood in for. The head of pull request 7 that the X, V and N
# rows review, the commit of main whose check runs F12 read, its parent, which the rows give as the base commit of pull
# request 7, and another head of it after a push, the head of F4's pull request 68.
IMPORT_HEAD = "1f75be806829420651c007d13be3b3b68d373b54"
IMPORT_BASE = "dc31d5ca75466673cbfe9c88d67fea70b7ff10a4"
MOVED_HEAD = F4_PULLS[68]["head"]["sha"]
# The reads and the writes of withdraw and verdict; draft makes none. The check runs of the import, and the marks of the
# review runs, which withdraw makes on each review run of a head when post holds the key.
APPROVAL_NAME = "repo-pairs/import-approved"
MARK_NAME = "repo-pairs/review-run"
IMPORT_CHECKS = f"repos/{REPO}/commits/{IMPORT_HEAD}/check-runs?check_name={APPROVAL_NAME}&filter=all&per_page=100"
CHECK_RUNS = f"repos/{REPO}/check-runs"
PULL_7_FILES = f"repos/{REPO}/pulls/7/files?per_page=100"
COMPARE = f"repos/{REPO}/compare/{IMPORT_BASE}...{IMPORT_HEAD}"
ITEM_7_LABELS = f"repos/{REPO}/issues/7/labels"
# The context that names the App's key in post. A case with the key gives it a stub that no step prints.
KEY_CONTEXT = "secrets.OSS_VERIFY_APP_PRIVATE_KEY"
# The jobs that the X, V and N rows run.
VERDICT_JOBS = ("withdraw", "verdict")

# F12, the check runs of a commit: `gh api --paginate
# 'repos/theorem-labs/rocq-linux-process-semantics/commits/<sha>/check-runs?filter=all&per_page=100'` for IMPORT_HEAD
# gave {"total_count": 66, "check_runs": [...]}, each of GitHub Actions (App 15368); this is one of them, trimmed to id,
# name, head_sha, conclusion and app.id. The same read with check_name=repo-pairs/import-approved, as withdraw makes it,
# answered {"total_count": 0, "check_runs": []}. The earlier approval of the X rows and of V13, a check run
# repo-pairs/import-approved of App 5447700 with the conclusion success, is that shape with those values, and X6's
# approval of another App is that shape with the App of GitHub Actions. The check runs that the stand-in gh makes on a
# POST, the marks and the approvals of the N rows among them, have that shape with what the POST gives.
F12_CHECK_RUN = {"id": 149110881495, "name": "trust", "head_sha": IMPORT_HEAD, "conclusion": "success",
                 "app": {"id": GITHUB_ACTIONS_APP_ID}}
EARLIER_APPROVAL = dict(F12_CHECK_RUN, id=149200000001, name=APPROVAL_NAME, app={"id": OSS_VERIFY_APP_ID})
OTHER_APP_APPROVAL = dict(F12_CHECK_RUN, id=149200000002, name=APPROVAL_NAME)
# F4 and F5, pull request 7 at IMPORT_HEAD and its changed files: the shape of `gh api
# repos/theorem-labs/rocq-linux-process-semantics/pulls/68` (open, 305 changed files), trimmed to number, state,
# head.sha, base.sha, base.ref and changed_files, and of `gh api --paginate
# 'repos/theorem-labs/rocq-linux-process-semantics/pulls/68/files?per_page=100'`, trimmed to filename, status and
# previous_filename, with the values of case (a): two Markdown files. No merged pull request of this repository
# renamed a file (`gh api graphql` over the first 100 files of each of its 124 merged pull requests), so V8's rename is
# that shape with the status renamed and a previous_filename, as GitHub documents it ("List pull requests files"). F13,
# the comparison of two commits: `gh api repos/theorem-labs/rocq-linux-process-semantics/compare/<base>...<head>` with
# IMPORT_BASE and IMPORT_HEAD gave {"status": "ahead", "total_commits": 1, "commits": [...], "files": [...]} with four
# files, each with filename and status and no previous_filename, as GitHub gives a file that no rename made ("Compare
# two commits"); the rows give it trimmed to files, with the files of each case in F5's shape.
IMPORT_PULL = {"number": 7, "state": "open", "head": {"sha": IMPORT_HEAD},
               "base": {"sha": IMPORT_BASE, "ref": "main"}, "changed_files": 2}
IMPORT_FILES = [{"filename": "README.md", "status": "modified"}, {"filename": "SCOPE.md", "status": "modified"}]
# D1: the draft T, with a backtick, $(id), a line `---` and a last newline, and the draft R of the raw output of D6
# and D7.
DRAFT_T = "Thanks for the report on `fork`.\nThe text keeps $(id) as it is.\n---\nThe fix is on main.\n"
DRAFT_R = "A raw draft that gh-aw did not validate.\n"


# F11, the agent's output, built from gh-aw v1.4.8's code and docs (the tag's sparse clone), not from the artifact of a
# live run. The output that gh-aw validated, agent_output.json, is {"items": [...], "errors": [...]}
# (actions/setup/js/collect_ndjson_output.cjs:445-460). An item of a script tool
# is {"type": <the tool's name with underscores>} with each of its inputs as a key of its own, and no other key
# (validateItemWithSafeJobConfig, collect_ndjson_output.cjs:139-169; reference/custom-safe-outputs.md, "Accessing Agent
# Output"); gh-aw trims its strings (sanitize_content.cjs:189). An add_labels or remove_labels item holds labels and
# item_number (pkg/workflow/safe_outputs_validation_config.go:159-166 and 578-585). The raw tool calls,
# safeoutputs.jsonl, are one JSON object a line, each the call's arguments with its type (safe_outputs_handlers.cjs:651,
# safe_outputs_append.cjs:24-31). So the item_number 8 of V11 and D3 never reaches agent_output.json, and the last
# newline of D1's draft does not either: the rows keep them in both files, to show that verdict and draft ignore the
# number and write the text byte for byte.
def agent_output(validated, raw=None):
    """AGENT_OUTPUT_FILES (F11) for the items VALIDATED of the output that gh-aw validated and the items RAW of the
    agent's tool calls (when None, the same items)."""
    calls = [dict({k: v for k, v in item.items() if k != "type"}, type=item["type"])
             for item in (validated if raw is None else raw)]
    return {"safeoutputs.jsonl": "".join(json.dumps(call) + "\n" for call in calls),
            "agent_output.json": json.dumps({"items": list(validated), "errors": []})}


def verdict_item(verdict, **more):
    """A review_verdict item of the agent's output (F11) with the verdict VERDICT, and MORE."""
    return {"type": "review_verdict", "verdict": verdict, **more}


def draft_item(text, **more):
    """An issue_draft item of the agent's output (F11) with the text TEXT, and MORE."""
    return {"type": "issue_draft", "text": text, **more}


def label_item(kind, number, *names):
    """An add_labels or remove_labels item (KIND) of the agent's output (F11) on item NUMBER, with the labels NAMES."""
    return {"type": kind, "labels": list(names), "item_number": number}


# Case (a) of the V rows: the review of IMPORT_HEAD of pull request 7 in run 99, its first attempt, whose two changed
# files are Markdown, with one review_verdict item pass, detection accepting the agent's output, the key in post, no
# earlier check run on the head, and no label on the item.
IMPORT_CASE = {"event": "workflow_run", "run_id": "99", "attempt": "1",
               "outputs": resolved("review", "pull", 7, IMPORT_HEAD), "validated": [verdict_item("pass")], "raw": None,
               "pull": IMPORT_PULL, "files": IMPORT_FILES, "checks": [], "api": {}, "fail": [], "key": True,
               "agent": "success", "detection": "true", "labels": {7: []}}
# The draft of k2 (h): the job draft for issue 7 in run 99, where the step that resolves the item gives the number 7 and
# the task draft, with one issue_draft item, the text T, on the event of an opened issue. draft makes no gh call.
DRAFT_CASE = {"event": "issues", "outputs": resolved("draft", "issue", 7), "validated": [draft_item(DRAFT_T)]}
# The runs of the cases that the rows have made, each made once.
CASE_RUNS = {}


def case_runner(review, wanted, store, given=None, **change):
    """The job runner of the jobs WANTED of review.lock.yml, with each job that they need but pre_activation and the
    jobs of GIVEN (those of an earlier attempt of the run, say), in case (a) with the changes CHANGE, the stand-in gh
    keeping the check runs STORE (CheckRuns). The keys of a case: the event of review_context, the id and the attempt
    of the run, and the outputs of the resolve step, whose number names the pull request (on workflow_dispatch, the
    input number too); the items of the validated and of the raw agent output (F11); the stand-in gh's answers of
    pulls/<number> (pull: one answer, or Answers), of the comparison of its base commit with the head (files, F13), its
    other answers (api), and the endpoints whose call fails (fail); the check runs of the head when the case starts
    (checks, F12), which run_case gives the stand-in gh; whether post holds the key; the agent job's result;
    detection_success; and the labels of each item. The runner stands in for gh-aw's jobs as W4 does, but the agent ends
    with that result and the output types of the validated output, and detection ends success with that
    detection_success."""
    case = dict(IMPORT_CASE, **change)
    lock, outputs = review["lock"], case["outputs"]
    ctx = review_context(case["event"])
    ctx.update({"github.run_id": case["run_id"], "github.run_attempt": case["attempt"]})
    if case["event"] == "workflow_dispatch":
        ctx["inputs.number"] = outputs["number"]
    if case["key"]:
        ctx[KEY_CONTEXT] = "post-key-stub"
    pull = case["pull"]
    base = (pull[0] if isinstance(pull, Answers) else pull)["base"]["sha"]
    api = {f"repos/{REPO}/pulls/{outputs['number']}": pull,
           f"repos/{REPO}/compare/{base}...{outputs['head']}": {"files": case["files"]}, **case["api"]}
    api.update(dict.fromkeys(case["fail"], GH_FAIL))
    stand_ins = gh_aw_stand_ins(lock)
    types = ",".join(dict.fromkeys(item["type"] for item in case["validated"]))
    stand_ins["agent"] = {"result": case["agent"], "outputs": {"output_types": types}}
    stand_ins["detection"] = {"result": "success", "outputs": {"detection_success": case["detection"]}}
    pre = {"result": "success", "outputs": dict(case["outputs"], activated="true")}
    return JobRunner(lock, ctx, jobs=with_needs(lock, wanted), given=dict(given or {}, pre_activation=pre),
                     stand_ins=stand_ins, api=api, labels=case["labels"], checks=store,
                     agent_output=agent_output(case["validated"], case["raw"]))


def run_case(review, wanted, **change):
    """The run of case_runner's jobs, each to its end, on the check runs of the case (checks), made once."""
    case = dict(IMPORT_CASE, **change)
    memo = json.dumps([id(review), list(wanted), case], sort_keys=True)
    if memo not in CASE_RUNS:
        checks = CheckRuns(*case["checks"])
        try:
            CASE_RUNS[memo] = run_to_end(case_runner(review, wanted, checks, **change))
        finally:
            checks.close()
    return CASE_RUNS[memo]


def import_writes(run):
    """The calls of RUN that write on a check run repo-pairs/import-approved, as k2 (a) to (w) count them: each call
    that writes but the label calls of withdraw and its POST of its mark, in order, as {"job", "call": (method,
    endpoint), "input": its --input read as JSON (None when it has none), "token": its GH_TOKEN}."""
    out = []
    for jid, job in run["jobs"].items():
        for c in writes(job.get("calls") or []):
            if not LABEL_CALL_RE.match(c["endpoint"]):
                try:
                    body = None if c["input"] is None else json.loads(c["input"])
                except ValueError:
                    body = c["input"]
                if isinstance(body, dict) and body.get("name") == MARK_NAME:
                    continue
                out.append({"job": jid, "call": (c["method"], c["endpoint"]), "input": body, "token": c["token"]})
    return out


def recorded():
    """The one write of k2 (a): verdict's POST of the check run repo-pairs/import-approved on IMPORT_HEAD for pull
    request 7, with the App's token."""
    return {"job": "verdict", "call": ("POST", CHECK_RUNS), "token": APP_TOKEN,
            "input": {"name": APPROVAL_NAME, "head_sha": IMPORT_HEAD,
                      "external_id": f"7:{IMPORT_HEAD}", "status": "completed", "conclusion": "success"}}


def is_withdrawal(write):
    """Whether WRITE is withdraw's PATCH of EARLIER_APPROVAL to the conclusion neutral, with the App's token, and an
    output title."""
    body = write["input"] if isinstance(write["input"], dict) else {}
    return (write["job"] == "withdraw" and write["call"] == ("PATCH", f"{CHECK_RUNS}/{EARLIER_APPROVAL['id']}")
            and body.get("conclusion") == "neutral" and bool((body.get("output") or {}).get("title"))
            and write["token"] == APP_TOKEN)


def shown(written):
    """The writes WRITTEN as a short list: the job, the method, the endpoint without the repository, and the conclusion
    that its --input gives."""
    return [" ".join([w["job"], w["call"][0], w["call"][1].removeprefix(f"repos/{REPO}/")]
                     + ([str(w["input"].get("conclusion"))] if isinstance(w["input"], dict) else [])) for w in written]


def results(run, *jobs):
    """The result of each job JOBS in RUN."""
    return {j: (run["jobs"].get(j) or {"result": "missing"})["result"] for j in jobs}


def report_withdrawal(report, review, row, case, verdict="success", **change):
    """Report ROW for CASE, case (a) from a head with an earlier approval of the App, with the changes CHANGE: withdraw
    makes one PATCH of that check run to neutral, nothing makes a POST, withdraw succeeds, and verdict ends VERDICT."""
    if review_missing(report, row, review, ("lock",)):
        return
    run = run_case(review, VERDICT_JOBS, **dict({"checks": [EARLIER_APPROVAL]}, **change))
    got, ended = import_writes(run), results(run, *VERDICT_JOBS)
    report(len(got) == 1 and is_withdrawal(got[0]) and ended == {"withdraw": "success", "verdict": verdict},
           f"{row:6} {case}: writes {shown(got)} (wanted withdraw's PATCH of check run {EARLIER_APPROVAL['id']} to"
           f" neutral with the App's token and an output title, and no POST), jobs {ended} (wanted withdraw success,"
           f" verdict {verdict})")


def report_none(report, review, row, case, **change):
    """Report ROW for CASE, case (a) with the changes CHANGE: no call writes on a check run, beside case (a), in which
    verdict records the check run (V1)."""
    if review_missing(report, row, review, ("lock",)):
        return
    got, base = import_writes(run_case(review, VERDICT_JOBS, **change)), import_writes(run_case(review, VERDICT_JOBS))
    report(not got and base == [recorded()],
           f"{row:6} {case}: writes {shown(got)} (wanted none), beside case (a), which writes {shown(base)} (wanted"
           " verdict's POST of the check run)")


def check_x1(report, review):
    """X1, k2 (m): case (a) from a head with an earlier approval of the App, with the verdict person: withdraw makes one
    PATCH of that check run to neutral, and nothing makes a POST."""
    report_withdrawal(report, review, "X1", "k2 (m), case (a) with an earlier approval and the verdict person",
                      validated=[verdict_item("person")])


def check_x2(report, review):
    """X2, k2 (n): as X1 with the verdict blocking: the same."""
    report_withdrawal(report, review, "X2", "k2 (n), case (a) with an earlier approval and the verdict blocking",
                      validated=[verdict_item("blocking")])


def check_x3(report, review):
    """X3, k2 (o): case (a) from a head with an earlier approval, with a threat: the same, and the compiled `if:` of
    verdict is false."""
    report_withdrawal(report, review, "X3", "k2 (o), case (a) with an earlier approval and a threat", verdict="skipped",
                      detection="false")


def check_x4(report, review):
    """X4, k2 (p) and (q): case (a) from a head with an earlier approval, with no review_verdict item in the agent's
    output: the same; and with the agent job's result failure: the same, and verdict does not run, since a need
    failed."""
    report_withdrawal(report, review, "X4", "k2 (p), case (a) with an earlier approval and no review_verdict item",
                      validated=[])
    report_withdrawal(report, review, "X4", "k2 (q), case (a) with an earlier approval and the agent's result failure",
                      verdict="skipped", agent="failure")


def check_x5(report, review):
    """X5: case (a) from a head with an earlier approval, with no key in post: withdraw and verdict make no call that
    writes and both succeed, where with the key withdraw withdraws it and verdict records the head again (V13)."""
    if review_missing(report, "X5", review, ("lock",)):
        return
    run = run_case(review, VERDICT_JOBS, checks=[EARLIER_APPROVAL], key=False)
    got, ended = import_writes(run), results(run, *VERDICT_JOBS)
    keyed = import_writes(run_case(review, VERDICT_JOBS, checks=[EARLIER_APPROVAL]))
    report(not got and set(ended.values()) == {"success"} and len(keyed) == 2 and is_withdrawal(keyed[0])
           and keyed[1] == recorded(),
           f"X5     case (a) with an earlier approval and no key in post: writes {shown(got)} (wanted none), jobs"
           f" {ended} (wanted each success); with the key it writes {shown(keyed)} (wanted withdraw's PATCH to neutral,"
           " then verdict's POST)")


def check_x6(report, review):
    """X6: case (a) from a head whose earlier success check run repo-pairs/import-approved is of another App, or from
    one with no earlier check run: no PATCH, where withdraw withdraws an approval of App 5447700 (V13)."""
    if review_missing(report, "X6", review, ("lock",)):
        return
    keyed = [w for w in import_writes(run_case(review, VERDICT_JOBS, checks=[EARLIER_APPROVAL])) if is_withdrawal(w)]
    for case, checks in (("an earlier success of another App, 15368", [OTHER_APP_APPROVAL]),
                         ("no earlier check run", [])):
        got = [w for w in import_writes(run_case(review, VERDICT_JOBS, checks=checks)) if w["call"][0] == "PATCH"]
        report(not got and len(keyed) == 1,
               f"X6     case (a) from a head with {case}: PATCHes {shown(got)} (wanted none), where an approval of App"
               f" {OSS_VERIFY_APP_ID} gets {len(keyed)} (wanted 1)")


def check_x7(report, review):
    """X7: as case (a) of an earlier approval with the task answer: withdraw makes no call but its label calls,
    succeeds, and the agent job's need on it holds (W4). With the task review and the read of the check runs failing:
    withdraw fails, makes no PATCH, and the agent does not start."""
    if review_missing(report, "X7", review, ("lock",)):
        return
    run = run_case(review, VERDICT_JOBS, event="issue_comment", outputs=resolved("answer", "pull", 7, IMPORT_HEAD),
                   checks=[EARLIER_APPROVAL])
    calls = (run["jobs"].get("withdraw") or {}).get("calls") or []
    others = [(c["method"], c["endpoint"]) for c in calls if not LABEL_CALL_RE.match(c["endpoint"])]
    labelled = [(c["method"], c["endpoint"]) for c in writes(calls) if LABEL_CALL_RE.match(c["endpoint"])]
    ended = results(run, "withdraw", "agent")
    report(not others and bool(labelled) and set(ended.values()) == {"success"},
           f"X7     the task answer with an earlier approval: withdraw's calls but its label calls {others} (wanted"
           f" none), its label writes {labelled} (wanted its label calls), jobs {ended} (wanted each success)")
    run = run_case(review, VERDICT_JOBS, checks=[EARLIER_APPROVAL], fail=[IMPORT_CHECKS])
    patches = [w for w in import_writes(run) if w["call"][0] == "PATCH"]
    ended = results(run, "withdraw", "agent")
    report(not patches and ended == {"withdraw": "failure", "agent": "skipped"},
           f"X7     the read of the check runs fails: PATCHes {shown(patches)} (wanted none), jobs {ended} (wanted"
           " withdraw failure, agent skipped)")


def check_v1(report, review):
    """V1, k2 (a): withdraw makes no call that writes; verdict makes one POST of the check run
    repo-pairs/import-approved on the head, external_id 7:<head>, conclusion success, with the App's token; and both
    succeed."""
    if review_missing(report, "V1", review, ("lock",)):
        return
    run = run_case(review, VERDICT_JOBS)
    got, ended = import_writes(run), results(run, *VERDICT_JOBS)
    report(got == [recorded()] and set(ended.values()) == {"success"},
           f"V1     k2 (a), Markdown files, the verdict pass, the reviewed head, no threat, the key: writes {got}"
           f" (wanted [{recorded()}]), jobs {ended} (wanted each success)")


def check_v2(report, review):
    """V2, k2 (b): case (a) with one .v file: no call that writes."""
    report_none(report, review, "V2", "k2 (b), case (a) with one .v file",
                files=[IMPORT_FILES[0], {"filename": "theories/LinuxProcessSem/Sys/Fs/Readdir.v",
                                         "status": "modified"}])


def check_v3(report, review):
    """V3, k2 (c): case (a) with the verdict person: none."""
    report_none(report, review, "V3", "k2 (c), case (a) with the verdict person", validated=[verdict_item("person")])


def check_v4(report, review):
    """V4, k2 (d): case (a) with the verdict blocking: none."""
    report_none(report, review, "V4", "k2 (d), case (a) with the verdict blocking",
                validated=[verdict_item("blocking")])


def check_v5(report, review):
    """V5, k2 (e): the first head differs, although a later read would give the reviewed head: no approval."""
    if review_missing(report, "V5", review, ("lock",)):
        return
    moved = dict(IMPORT_PULL, head={"sha": MOVED_HEAD})
    run = run_case(review, VERDICT_JOBS, pull=Answers((moved, IMPORT_PULL)))
    base = run_case(review, VERDICT_JOBS, pull=Answers((IMPORT_PULL, IMPORT_PULL)))
    got, passed = import_writes(run), import_writes(base)
    ended = results(run, "verdict")["verdict"]
    report(not got and passed == [recorded()] and ended == "success",
           f"V5     k2 (e), first head differs, later head would be reviewed H: writes {shown(got)} (wanted none),"
           f" verdict {ended} (wanted success); both reads at H write {shown(passed)} (wanted approval on 7:H)")


def check_v6(report, review):
    """V6, k2 (f): case (a) with a threat: the compiled `if:` of verdict is false, and no call writes; with
    detection_success true it is true, and verdict records the check run."""
    if review_missing(report, "V6", review, ("lock",)):
        return
    run, base = run_case(review, VERDICT_JOBS, detection="false"), run_case(review, VERDICT_JOBS)
    got, ran = import_writes(run), results(run, "verdict")["verdict"]
    report(not got and ran == "skipped" and import_writes(base) == [recorded()],
           f"V6     k2 (f), case (a) with a threat: verdict {ran} (wanted skipped), writes {shown(got)} (wanted none);"
           f" with detection_success true verdict {results(base, 'verdict')['verdict']} and writes"
           f" {shown(import_writes(base))} (wanted its POST)")


def check_v7(report, review):
    """V7, k2 (g): case (a) with no key in post: no call that writes, the steps that mint the App's token are skipped,
    and each step that runs ends 0, beside case (a), which records."""
    if review_missing(report, "V7", review, ("lock",)):
        return
    run = run_case(review, VERDICT_JOBS, key=False)
    got, base = import_writes(run), import_writes(run_case(review, VERDICT_JOBS))
    steps = [s for j in VERDICT_JOBS for s in (run["jobs"].get(j) or {}).get("steps") or []]
    mints = [s["outcome"] for s in steps if str(s["uses"] or "").split("@", 1)[0] == APP_TOKEN_ACTION]
    failed = [s["name"] for s in steps if s["outcome"] == "failure"]
    report(not got and mints == ["skipped", "skipped"] and not run["app_tokens"] and not failed
           and base == [recorded()],
           f"V7     k2 (g), case (a) with no key in post: writes {shown(got)} (wanted none), the steps that mint the"
           f" App's token {mints} (wanted one in each job, each skipped), failed steps {failed} (wanted none); case (a)"
           f" writes {shown(base)} (wanted verdict's POST)")


def check_v8(report, review):
    """V8: case (a) with a file renamed from x.v to x.md: none."""
    report_none(report, review, "V8", "case (a) with x.v renamed to x.md",
                files=[IMPORT_FILES[0], {"filename": "x.md", "status": "renamed", "previous_filename": "x.v"}])


def check_v9(report, review):
    """V9: case (a) with changed_files 301 and the 300 files that the comparison of two commits lists at most: none."""
    report_none(report, review, "V9", "case (a) with 301 changed files and 300 listed",
                pull=dict(IMPORT_PULL, changed_files=301),
                files=[{"filename": f"notes/{n}.md", "status": "added"} for n in range(300)])


def check_v10(report, review):
    """V10: case (a) with the task answer: none."""
    report_none(report, review, "V10", "case (a) with the task answer", event="issue_comment",
                outputs=resolved("answer", "pull", 7, IMPORT_HEAD))


def check_v11(report, review):
    """V11: case (a) where the agent's item also names item_number 8: the check run names 7:<head>; with two
    review_verdict items: none."""
    if review_missing(report, "V11", review, ("lock",)):
        return
    got = import_writes(run_case(review, VERDICT_JOBS, validated=[verdict_item("pass", item_number=8)]))
    report(got == [recorded()], f"V11    case (a) with item_number 8 in the item: writes {got} (wanted [{recorded()}])")
    report_none(report, review, "V11", "case (a) with two review_verdict items pass",
                validated=[verdict_item("pass"), verdict_item("pass")])


def check_v12(report, review):
    """V12: case (a) with the read of the files, the comparison of the base commit with the head, failing: verdict
    fails, and no call writes."""
    if review_missing(report, "V12", review, ("lock",)):
        return
    run = run_case(review, VERDICT_JOBS, fail=[COMPARE])
    got, ended = import_writes(run), results(run, "verdict")
    report(not got and ended == {"verdict": "failure"},
           f"V12    case (a) with the read of the files failing: writes {shown(got)} (wanted none), jobs {ended}"
           " (wanted verdict failure)")


def check_v13(report, review):
    """V13, k2 (r): case (a) from a head with an earlier approval of the App: withdraw makes one PATCH to neutral, then
    verdict makes one POST of the check run with the conclusion success."""
    if review_missing(report, "V13", review, ("lock",)):
        return
    run = run_case(review, VERDICT_JOBS, checks=[EARLIER_APPROVAL])
    got, ended = import_writes(run), results(run, *VERDICT_JOBS)
    report(len(got) == 2 and is_withdrawal(got[0]) and got[1] == recorded() and set(ended.values()) == {"success"},
           f"V13    k2 (r), case (a) with an earlier approval: writes {shown(got)} (wanted withdraw's PATCH to neutral,"
           f" then verdict's POST), jobs {ended} (wanted each success)")


def check_v14(report, review):
    """V14, k2 (s): case (a) where the raw output holds a review_verdict pass and the validated output holds none: no
    call that writes."""
    report_none(report, review, "V14", "k2 (s), raw output pass, validated output no verdict", validated=[],
                raw=[verdict_item("pass")])


def check_v15(report, review):
    """V15, k2 (t): case (a) where the raw output holds pass and the validated output holds blocking: no call that
    writes."""
    report_none(report, review, "V15", "k2 (t), raw output pass, validated output blocking",
                validated=[verdict_item("blocking")], raw=[verdict_item("pass")])


def check_v16(report, review):
    """V16, k2 (w): case (a) where the raw output holds blocking and the validated output holds pass: one POST as in
    V1."""
    if review_missing(report, "V16", review, ("lock",)):
        return
    got = import_writes(run_case(review, VERDICT_JOBS, raw=[verdict_item("blocking")]))
    report(got == [recorded()],
           f"V16    k2 (w), raw output blocking, validated output pass: writes {got} (wanted [{recorded()}])")


def check_v17(report, review):
    """V17, k2 (ak): case (a) where the stand-in gh gives the reviewed head at the first read of pulls/7 and another
    head at the second, which verdict makes after its read of the files: none, beside case (a), which writes."""
    if review_missing(report, "V17", review, ("lock",)):
        return
    run = run_case(review, VERDICT_JOBS, pull=Answers((IMPORT_PULL, dict(IMPORT_PULL, head={"sha": MOVED_HEAD}))))
    got, base = import_writes(run), import_writes(run_case(review, VERDICT_JOBS))
    reads = [c["endpoint"].removeprefix(f"repos/{REPO}/")
             for c in (run["jobs"].get("verdict") or {}).get("calls") or [] if c["method"] == "GET"]
    want = ["pulls/7", COMPARE.removeprefix(f"repos/{REPO}/"), "pulls/7"]
    report(not got and base == [recorded()] and reads == want,
           f"V17    k2 (ak), case (a) where pulls/7 gives the reviewed head and then another head: writes"
           f" {shown(got)} (wanted none), verdict's reads {reads} (wanted {want}), beside case (a), which writes"
           f" {shown(base)} (wanted verdict's POST)")


def check_v18(report, review):
    """V18, k2 (al): case (a) where the one changed file is .github/review.md, which passes verdict's other conditions
    (each name ends with .md, every changed file listed, the head unchanged): none, since condition (d) holds only when
    no changed file is under .github/; and where the one change is a rename of .github/review.md to docs/review.md:
    none, since (d) reads the earlier path of a rename too."""
    for case, file in (("the one changed file .github/review.md",
                        {"filename": ".github/review.md", "status": "modified"}),
                       ("the one change a rename of .github/review.md to docs/review.md",
                        {"filename": "docs/review.md", "status": "renamed", "previous_filename": ".github/review.md"})):
        report_none(report, review, "V18", f"k2 (al), case (a) with {case}", pull=dict(IMPORT_PULL, changed_files=1),
                    files=[file])


def check_v19(report, review):
    """V19, k2 (am): as k2 (b), where both reads of pulls/7 give the reviewed head and pulls/7/files lists only the two
    Markdown files, as for another head pushed and taken back between them, while the comparison of the base commit
    with the reviewed head lists the .v file: none, since verdict takes the files from that comparison."""
    report_none(report, review, "V19", "k2 (am), as k2 (b) where pulls/7/files lists only Markdown files and the"
                " comparison lists the .v file", api={PULL_7_FILES: IMPORT_FILES},
                files=[IMPORT_FILES[0],
                       {"filename": "theories/LinuxProcessSem/Sys/Fs/Readdir.v", "status": "modified"}])


def check_v20(report, review):
    """V20, k2 (an): case (a) where the one change is a rename of notes.txt to notes.md: none, since the Markdown
    condition reads the earlier path of a rename too."""
    report_none(report, review, "V20", "k2 (an), case (a) with the one change a rename of notes.txt to notes.md",
                pull=dict(IMPORT_PULL, changed_files=1),
                files=[{"filename": "notes.md", "status": "renamed", "previous_filename": "notes.txt"}])


def check_v21(report, review):
    """V21: verdict independently refuses a non-main pull request even with resolved review outputs."""
    if review_missing(report, "V21", review, ("lock",)):
        return
    run = run_case(review, VERDICT_JOBS, pull=dict(IMPORT_PULL, base={"sha": IMPORT_BASE,
                                                                   "ref": "procstate-migration"}))
    got, base = import_writes(run), import_writes(run_case(review, VERDICT_JOBS))
    ended = results(run, "verdict")["verdict"]
    report(not got and base == [recorded()] and ended == "success",
           f"V21    non-main base with resolved task review: writes {shown(got)} (wanted none), verdict {ended}"
           f" (wanted success); main writes {shown(base)} (wanted approval on 7:H)")


def check_v22(report, review):
    """V22: verdict refuses a closed pull request even if its resolved outputs still name an open review."""
    if review_missing(report, "V22", review, ("lock",)):
        return
    run = run_case(review, VERDICT_JOBS, pull=dict(IMPORT_PULL, state="closed"))
    got, base = import_writes(run), import_writes(run_case(review, VERDICT_JOBS))
    ended = results(run, "verdict")["verdict"]
    report(not got and base == [recorded()] and ended == "success",
           f"V22    closed pull request: writes {shown(got)} (wanted none), verdict {ended} (wanted success); open"
           f" writes {shown(base)} (wanted approval on 7:H)")


def check_v23(report, review):
    """V23: a mutable base reference is not the immutable base commit required to bind the changed-file comparison."""
    if review_missing(report, "V23", review, ("lock",)):
        return
    run = run_case(review, VERDICT_JOBS, pull=dict(IMPORT_PULL, base={"sha": "main", "ref": "main"}))
    got, base = import_writes(run), import_writes(run_case(review, VERDICT_JOBS))
    ended = results(run, "verdict")["verdict"]
    compared = [c["endpoint"] for c in run["jobs"]["verdict"].get("calls") or [] if "/compare/" in c["endpoint"]]
    report(not got and not compared and base == [recorded()] and ended == "failure",
           f"V23    mutable base main in place of a commit: writes {shown(got)}, comparisons {compared} (wanted"
           f" neither), verdict {ended} (wanted failure); commit base writes {shown(base)} (wanted approval on 7:H)")



def draft_run(review, **change):
    """The run of draft, with each job that it needs, in the case of k2 (h) with the changes CHANGE."""
    return run_case(review, ("draft",), **dict(DRAFT_CASE, **change))


def draft_artifact(number=7):
    """The one artifact of k2 (h) for the issue NUMBER: issue-draft-<NUMBER>, with the file issue-draft.txt whose lines
    are `issue: <NUMBER>`, `run: 99` and `---`, then DRAFT_T byte for byte."""
    text = f"issue: {number}\nrun: 99\n---\n{DRAFT_T}"
    return {"name": f"issue-draft-{number}", "files": {"issue-draft.txt": text.encode()}}


def report_no_draft(report, review, row, case, **change):
    """Report ROW for CASE, the case of k2 (h) with the changes CHANGE: draft stops, succeeding with no artifact,
    beside the case of k2 (h), in which it makes one."""
    if review_missing(report, row, review, ("lock",)):
        return
    run, base = draft_run(review, **change), draft_run(review)["artifacts"]
    ended, got = results(run, "draft")["draft"], run["artifacts"]
    report(ended == "success" and not got and base == [draft_artifact()],
           f"{row:6} {case}: draft {ended} (wanted success), artifacts {[a['name'] for a in got]} (wanted none),"
           f" beside k2 (h), which makes {[a['name'] for a in base]} (wanted ['issue-draft-7'] with T)")


def check_d1(report, review):
    """D1, k2 (h): draft for issue 7 in run 99, where the step that resolves the item gives the number 7 and the task
    draft, with one issue_draft item, the text T: one artifact issue-draft-7 with one file issue-draft.txt, whose lines
    are `issue: 7`, `run: 99` and `---`, then T byte for byte."""
    if review_missing(report, "D1", review, ("lock",)):
        return
    run = draft_run(review)
    report(run["artifacts"] == [draft_artifact()],
           f"D1     k2 (h), the resolve step giving the number 7 and the task draft, the draft T, run 99: artifacts"
           f" {run['artifacts']} (wanted [{draft_artifact()}]), jobs {results(run, 'draft')}")


def check_d2(report, review):
    """D2: as k2 (h), with a threat: the compiled `if:` of draft is false, and no artifact is made."""
    if review_missing(report, "D2", review, ("lock",)):
        return
    run = draft_run(review, detection="false")
    ran, base = results(run, "draft")["draft"], draft_run(review)["artifacts"]
    report(ran == "skipped" and not run["artifacts"] and base == [draft_artifact()],
           f"D2     as k2 (h), with a threat: draft {ran} (wanted skipped), artifacts"
           f" {[a['name'] for a in run['artifacts']]} (wanted none), beside k2 (h), which makes"
           f" {[a['name'] for a in base]} (wanted ['issue-draft-7'] with T)")


def check_d3(report, review):
    """D3, k2 (ah): as k2 (h), where gh-aw's validated issue_draft item also names the issue 8 (item_number 8): one
    artifact issue-draft-7 whose first line is `issue: 7`."""
    if review_missing(report, "D3", review, ("lock",)):
        return
    got = draft_run(review, validated=[draft_item(DRAFT_T, item_number=8)])["artifacts"]
    report(got == [draft_artifact()],
           f"D3     k2 (ah), as k2 (h) with item_number 8 in the validated draft item: artifacts {got} (wanted"
           f" [{draft_artifact()}])")


def check_d4(report, review):
    """D4: as k2 (h), on a run by hand for pull request 7, for which the step that resolves the item gives the task
    review: no artifact."""
    report_no_draft(report, review, "D4", "as k2 (h), the task review of pull request 7 by hand",
                    event="workflow_dispatch", outputs=resolved("review", "pull", 7, IMPORT_HEAD))


def check_d5(report, review):
    """D5: as k2 (h), with two issue_draft items, or with none: no artifact."""
    report_no_draft(report, review, "D5", "as k2 (h), with two issue_draft items",
                    validated=[draft_item(DRAFT_T), draft_item(DRAFT_R)])
    report_no_draft(report, review, "D5", "as k2 (h), with no issue_draft item", validated=[])


def check_d6(report, review):
    """D6, k2 (u): as k2 (h), where the raw output holds a draft R and the validated output holds none: no artifact."""
    report_no_draft(report, review, "D6", "k2 (u), raw output the draft R, validated output no draft", validated=[],
                    raw=[draft_item(DRAFT_R)])


def check_d7(report, review):
    """D7, k2 (v): as k2 (h), where the raw output holds R and the validated output holds T: one artifact whose text
    is T byte for byte."""
    if review_missing(report, "D7", review, ("lock",)):
        return
    got = draft_run(review, raw=[draft_item(DRAFT_R)])["artifacts"]
    report(got == [draft_artifact()],
           f"D7     k2 (v), raw output R, validated output T: artifacts {got} (wanted [{draft_artifact()}])")


def check_d8(report, review):
    """D8, k2 (ai): as k2 (h), where the step that resolves the item gives the task answer, as on a run by hand for
    issue 7 after its first reply posted, and the validated output holds one issue_draft item: no artifact."""
    report_no_draft(report, review, "D8", "k2 (ai), the task answer of issue 7 by hand, with one issue_draft item",
                    event="workflow_dispatch", outputs=resolved("answer", "issue", 7))


def check_d9(report, review):
    """D9, k2 (h): as k2 (h), where the step that resolves the item gives the number 12 and the task draft while the
    event still names issue 7 (github.event.issue.number on issues, inputs.number on workflow_dispatch): one artifact
    issue-draft-12 whose first line is `issue: 12`, and no issue-draft-7, so draft reads no number of the event."""
    if review_missing(report, "D9", review, ("lock",)):
        return
    for event in ("issues", "workflow_dispatch"):
        got = draft_run(review, event=event, outputs=resolved("draft", "issue", 12))["artifacts"]
        first = [a["files"].get("issue-draft.txt", b"").decode().partition("\n")[0] for a in got]
        report(got == [draft_artifact(12)],
               f"D9     k2 (h), the resolve step giving the number 12 and the task draft, the event {event} naming 7:"
               f" artifacts {[a['name'] for a in got]} with first lines {first} (wanted ['issue-draft-12'] with"
               " ['issue: 12'] and T, and no issue-draft-7)")


# L1 to L5: item 7 with no key in post, a pull request, whose run reviews its head after a push of the author, and an
# issue, whose run answers a comment of the author. In L1 to L4, k2 (x) to (aa), it carries waits-on-author.
LABEL_ITEMS = (
    ("pull request 7", {"event": "workflow_run", "outputs": resolved("review", "pull", 7, IMPORT_HEAD)}),
    ("issue 7", {"event": "issue_comment", "outputs": resolved("answer", "issue", 7)}),
)
# The label writes of withdraw on item 7: waits-on-theorem on, waits-on-author off.
WITHDRAW_LABELS = [("DELETE", f"{ITEM_7_LABELS}/waits-on-author"), ("POST", ITEM_7_LABELS)]


def report_labels(report, review, row, case, want, **change):
    """Report ROW for CASE, for each item of LABEL_ITEMS with waits-on-author and no key in post, each job of
    review.lock.yml after pre_activation run with the changes CHANGE: the item carries the labels WANT after the run,
    and withdraw took waits-on-author off and put waits-on-theorem on with the workflow's own token."""
    if review_missing(report, row, review, ("lock",)):
        return
    for item, event in LABEL_ITEMS:
        run = run_case(review, tuple(review["lock"].get("jobs") or {}),
                       **dict(event, key=False, labels={7: ["waits-on-author"]}, **change))
        calls = [c for c in writes((run["jobs"].get("withdraw") or {}).get("calls") or [])
                 if LABEL_CALL_RE.match(c["endpoint"])]
        labelled, tokens = sorted((c["method"], c["endpoint"]) for c in calls), sorted({c["token"] for c in calls})
        got = run["labels"][7]
        report(got == want and labelled == WITHDRAW_LABELS and tokens == [WORKFLOW_TOKEN],
               f"{row:6} {case}, {item} with waits-on-author and no key in post: labels after the run {got} (wanted"
               f" {want}); withdraw's label writes {labelled} with GH_TOKEN {tokens} (wanted {WITHDRAW_LABELS} with"
               f" [{WORKFLOW_TOKEN!r}], the workflow's own)")


# k2 (x) and (aa): the validated output of a run that gives the item to its author, and of one that takes
# waits-on-theorem off and sets none.
TO_AUTHOR = [label_item("add_labels", 7, "waits-on-author"), label_item("remove_labels", 7, "waits-on-theorem")]
TO_NONE = [label_item("remove_labels", 7, "waits-on-theorem")]


def check_l1(report, review):
    """L1, k2 (x): a run with a threat, whose output would give the item to its author: the item carries
    waits-on-theorem alone, which withdraw wrote with the workflow's own token."""
    report_labels(report, review, "L1", "k2 (x), a run with a threat", ["waits-on-theorem"], detection="false",
                  validated=TO_AUTHOR)


def check_l2(report, review):
    """L2, k2 (y): a run whose agent job's result is failure: the same."""
    report_labels(report, review, "L2", "k2 (y), the agent's result failure", ["waits-on-theorem"], agent="failure",
                  validated=[])


def check_l3(report, review):
    """L3, k2 (z): a run whose agent job's result is cancelled after its time limit: the same."""
    report_labels(report, review, "L3", "k2 (z), the agent's result cancelled", ["waits-on-theorem"],
                  agent="cancelled", validated=[])


def check_l4(report, review):
    """L4, k2 (aa): a run whose safe outputs gh-aw accepts: where the validated output adds waits-on-author and removes
    waits-on-theorem, the item carries waits-on-author alone after the run; where it removes waits-on-theorem and adds
    no label, the item carries no label."""
    report_labels(report, review, "L4", "k2 (aa), accepted output that gives the item to its author",
                  ["waits-on-author"], validated=TO_AUTHOR)
    report_labels(report, review, "L4", "k2 (aa), accepted output that takes waits-on-theorem off", [],
                  validated=TO_NONE)


def check_l5(report, review):
    """L5: on each item of LABEL_ITEMS, here with no label and no key in post, withdraw's DELETE of waits-on-author
    answers 404 as gh does: withdraw and the agent succeed, and after the run the item carries waits-on-theorem alone,
    which withdraw wrote with the workflow's own token. Where the item carries waits-on-author and that DELETE fails
    with another error, withdraw fails at that step, which shows the error, and the agent does not start."""
    if review_missing(report, "L5", review, ("lock",)):
        return
    jobs, deleted = tuple(review["lock"].get("jobs") or {}), f"{ITEM_7_LABELS}/waits-on-author"
    for item, event in LABEL_ITEMS:
        run = run_case(review, jobs, **dict(event, key=False, labels={7: []}))
        calls = [c for c in writes((run["jobs"].get("withdraw") or {}).get("calls") or [])
                 if LABEL_CALL_RE.match(c["endpoint"])]
        labelled, tokens = sorted((c["method"], c["endpoint"]) for c in calls), sorted({c["token"] for c in calls})
        got, ended = run["labels"][7], results(run, "withdraw", "agent")
        report(got == ["waits-on-theorem"] and labelled == WITHDRAW_LABELS and tokens == [WORKFLOW_TOKEN]
               and set(ended.values()) == {"success"},
               f"L5     {item} with no label and no key in post, the DELETE of waits-on-author answering 404: labels"
               f" after the run {got} (wanted ['waits-on-theorem']); withdraw's label writes {labelled} with GH_TOKEN"
               f" {tokens} (wanted {WITHDRAW_LABELS} with [{WORKFLOW_TOKEN!r}]), jobs {ended} (wanted each success)")
        run = run_case(review, jobs, **dict(event, key=False, labels={7: ["waits-on-author"]}, fail=[deleted]))
        ended = results(run, "withdraw", "agent")
        failed = [(s["name"], "as the case asks" in s["stderr"])
                  for s in (run["jobs"].get("withdraw") or {}).get("steps") or [] if s["outcome"] == "failure"]
        want = [("Set the label waits-on-theorem", True)]
        report(ended == {"withdraw": "failure", "agent": "skipped"} and failed == want,
               f"L5     {item} with waits-on-author, the DELETE of that label failing with another error than 404:"
               f" jobs {ended} (wanted withdraw failure, agent skipped), failed steps (name, shows the error) {failed}"
               f" (wanted {want})")


# N1 to N19, k2 (ao) to (be): review runs of IMPORT_HEAD made by the job runner on one set of check runs, each in the
# order that its case asks for, as interleave makes it with the job-level concurrency of the lock file. Run A is case
# (a) on workflow_run; run B, a run by hand of the same pull request and head, so that the two start in different
# run-level groups and can be under way at once.
RUN_A = {"run_id": "101"}
RUN_B = {"run_id": "102", "event": "workflow_dispatch"}
# k2 (as): a second earlier approval of the App on the head.
SECOND_APPROVAL = dict(EARLIER_APPROVAL, id=149200000003)


def run_newest(review, runs, order, store=None):
    """The runs RUNS of a case, each the changes of case (a) for case_runner, with "wanted", the jobs of the run when
    they are not VERDICT_JOBS, made by the job runner on the check runs STORE (when None, a CheckRuns of its own, with
    none at the start) by the moves that ORDER(store, *runners) gives (interleave). Returns the finished run of each,
    and the check runs at the end."""
    own = store is None
    store = CheckRuns() if own else store
    runners = []
    try:
        for change in runs:
            change = dict(change)
            runners.append(case_runner(review, change.pop("wanted", VERDICT_JOBS), store, **change))
        interleave(runners, order(store, *runners))
        return [r.finish() for r in runners], store.all()
    finally:
        for r in runners:
            r.close()
        if own:
            store.close()


def standing(checks):
    """The approvals that stand on IMPORT_HEAD in CHECKS: its check runs repo-pairs/import-approved with the conclusion
    success."""
    return [c for c in checks if c["name"] == APPROVAL_NAME and c["head_sha"] == IMPORT_HEAD
            and c.get("conclusion") == "success"]


def approvals(checks):
    """The check runs repo-pairs/import-approved of the App on IMPORT_HEAD in CHECKS, oldest first."""
    return sorted((c for c in checks if c["name"] == APPROVAL_NAME and c["head_sha"] == IMPORT_HEAD
                   and c["app"]["id"] == OSS_VERIFY_APP_ID), key=lambda c: c["id"])


def mark_run(c):
    """The id of the run of the mark C: the last part of its external_id <number>:<head>:<run id>."""
    return c["external_id"].rsplit(":", 1)[1]


def marks(checks):
    """The marks of the App on IMPORT_HEAD in CHECKS, oldest first, each as the id of its run (mark_run)."""
    return [mark_run(c) for c in sorted(
        (c for c in checks if c["name"] == MARK_NAME and c["head_sha"] == IMPORT_HEAD
         and c["app"]["id"] == OSS_VERIFY_APP_ID), key=lambda c: c["id"])]


def check_writes(run, jid):
    """The writes of the job JID of RUN on check runs, marks included, in order, each as (method, the name that a POST
    gives or the id that a PATCH names, the conclusion that it gives)."""
    out = []
    for c in writes((run["jobs"].get(jid) or {}).get("calls") or []):
        if c["endpoint"] == CHECK_RUNS or c["endpoint"].startswith(CHECK_RUNS + "/"):
            body = json.loads(c["input"]) if c["input"] else {}
            named = body.get("name") if c["method"] == "POST" else int(c["endpoint"].rsplit("/", 1)[1])
            out.append((c["method"], named, body.get("conclusion")))
    return out


def takeback_then_mark(*ids):
    """withdraw's writes on check runs (check_writes) when it takes back the approvals IDS and then makes its mark."""
    return [("PATCH", i, "neutral") for i in ids] + [("POST", MARK_NAME, "neutral")]


def shown_checks(checks):
    """The check runs CHECKS as a short list: the id, the name without repo-pairs/, the conclusion, and the run of a
    mark."""
    return [" ".join([str(c["id"]), c["name"].removeprefix("repo-pairs/"), str(c.get("conclusion"))]
                     + ([f"run {mark_run(c)}"] if c["name"] == MARK_NAME
                        and c["app"]["id"] == OSS_VERIFY_APP_ID else [])) for c in checks]


def mark_by(store, app, run_id):
    """The move of a case that adds to STORE a mark on IMPORT_HEAD of the App APP for the run RUN_ID, as GitHub shows a
    mark that no job of the case makes."""
    return lambda: store.add(name=MARK_NAME, head_sha=IMPORT_HEAD, external_id=f"7:{IMPORT_HEAD}:{run_id}",
                             status="completed", conclusion="neutral", app={"id": app})


def check_n1(report, review):
    """N1, k2 (ao): case (a) for A, where A's first read of the marks finds a mark of B with a higher id than A's, from
    a B that is still running (its start job alone has run) or that gave a person verdict: A writes no approval."""
    if review_missing(report, "N1", review, ("lock",)):
        return
    for case, through in (("still running", "withdraw"), ("that gave a person verdict", "verdict")):
        (a, b), checks = run_newest(review, [RUN_A, dict(RUN_B, validated=[verdict_item("person")])],
                                    lambda store, a, b: [(a, "withdraw", None), (b, through, None),
                                                         (a, "verdict", None)])
        got, ended = import_writes(a) + import_writes(b), results(a, *VERDICT_JOBS)
        order = marks(checks)
        report(not got and order == ["101", "102"] and set(ended.values()) == {"success"},
               f"N1     k2 (ao), A's first read finds a newer mark of B, a B {case}: writes {shown(got)} (wanted none),"
               f" the marks by run, oldest first {order} (wanted ['101', '102']), A's jobs {ended} (wanted each"
               " success)")


def check_n2(report, review):
    """N2, k2 (ap): case (a) for A, where A's first read finds its own mark the newest, and its second read, after its
    POST, finds a mark of B with a higher id: A makes one POST of repo-pairs/import-approved with success, then one
    PATCH of that check run to neutral."""
    if review_missing(report, "N2", review, ("lock",)):
        return
    (a,), checks = run_newest(review, [RUN_A], lambda store, a: [
        (a, "verdict", "recheck"), mark_by(store, OSS_VERIFY_APP_ID, RUN_B["run_id"]), (a, "verdict", None)])
    ids = [c["id"] for c in approvals(checks)]
    got, want = check_writes(a, "verdict"), [("POST", APPROVAL_NAME, "success"), ("PATCH", ids[0] if ids else None,
                                                                                   "neutral")]
    report(got == want and not standing(checks),
           f"N2     k2 (ap), A's second read finds a newer mark of B: verdict's writes {got} (wanted {want}), approvals"
           f" that stand {shown_checks(standing(checks))} (wanted none)")


def check_n3(report, review):
    """N3, k2 (aq): case (a) for A, where both of A's reads find its own mark the newest, and then B starts on the same
    head: B's withdraw makes one PATCH of A's approval to neutral and then its mark, so that no approval stands."""
    if review_missing(report, "N3", review, ("lock",)):
        return
    (a, b), checks = run_newest(review, [RUN_A, dict(RUN_B, wanted=("withdraw",))],
                                lambda store, a, b: [(a, "verdict", None), (b, "withdraw", None)])
    ids = [c["id"] for c in approvals(checks)]
    got, want = check_writes(b, "withdraw"), takeback_then_mark(*ids[:1])
    report(import_writes(a) == [recorded()] and got == want and not standing(checks),
           f"N3     k2 (aq), A approves, then B starts: A writes {shown(import_writes(a))} (wanted verdict's POST), B's"
           f" withdraw writes {got} (wanted {want}), approvals that stand {shown_checks(standing(checks))} (wanted"
           " none)")


def check_n4(report, review):
    """N4, k2 (ar): case (a) for B, where the head holds A's mark and no approval, since A gave a person verdict: B
    makes one POST of repo-pairs/import-approved with success, and nothing patches it."""
    if review_missing(report, "N4", review, ("lock",)):
        return
    (a, b), checks = run_newest(review, [dict(RUN_A, validated=[verdict_item("person")]), RUN_B],
                                lambda store, a, b: [(a, "verdict", None), (b, "verdict", None)])
    got = import_writes(a) + import_writes(b)
    report(got == [recorded()] and [c["external_id"] for c in standing(checks)] == [f"7:{IMPORT_HEAD}"],
           f"N4     k2 (ar), A gave a person verdict, B passes: writes {shown(got)} (wanted B's POST alone), approvals"
           f" that stand {shown_checks(standing(checks))} (wanted B's)")


def check_n5(report, review):
    """N5, k2 (as): as k2 (m), from a head with one earlier approval of the App, and with two: the stand-in's record
    shows withdraw's PATCH of each earlier approval before its POST of its mark."""
    if review_missing(report, "N5", review, ("lock",)):
        return
    for case, earlier in (("one earlier approval", [EARLIER_APPROVAL]),
                          ("two earlier approvals", [EARLIER_APPROVAL, SECOND_APPROVAL])):
        got = check_writes(run_case(review, VERDICT_JOBS, checks=earlier, validated=[verdict_item("person")]),
                           "withdraw")
        want = takeback_then_mark(*(c["id"] for c in earlier))
        report(got == want, f"N5     k2 (as), as k2 (m) with {case}: withdraw's writes {got} (wanted {want})")


def check_n6(report, review):
    """N6, k2 (at): case (a) for A, where the head also holds a check run repo-pairs/review-run of another App, GitHub
    Actions, with a higher id than A's mark: one POST of repo-pairs/import-approved with success, and nothing patches
    it."""
    if review_missing(report, "N6", review, ("lock",)):
        return
    (a,), checks = run_newest(review, [RUN_A], lambda store, a: [
        (a, "withdraw", None), mark_by(store, GITHUB_ACTIONS_APP_ID, RUN_B["run_id"]), (a, "verdict", None)])
    order = [(c["app"]["id"], mark_run(c)) for c in checks if c["name"] == MARK_NAME]
    report(import_writes(a) == [recorded()] and order == [(OSS_VERIFY_APP_ID, "101"), (GITHUB_ACTIONS_APP_ID, "102")]
           and len(standing(checks)) == 1,
           f"N6     k2 (at), a newer review-run of another App: writes {shown(import_writes(a))} (wanted verdict's POST"
           f" alone), the review-run check runs by (App, run), oldest first {order}, approvals that stand"
           f" {shown_checks(standing(checks))} (wanted A's)")


def check_n7(report, review):
    """N7, k2 (au): as k2 (r) for B, from A's approval, where B's approval has a higher check run id than B's mark, and
    then the start job of another run of the same head, C, runs: its withdraw makes one PATCH of B's approval to
    neutral, whatever its id, and then its own mark, which is the newest, so that C's verdict decides the head."""
    if review_missing(report, "N7", review, ("lock",)):
        return
    (a, b, c), checks = run_newest(review, [RUN_A, RUN_B, {"run_id": "103", "wanted": ("withdraw",)}],
                                   lambda store, a, b, c: [(a, "verdict", None), (b, "verdict", None),
                                                           (c, "withdraw", None)])
    ids = [x["id"] for x in approvals(checks)]
    b_mark = next((x["id"] for x in checks if x["name"] == MARK_NAME and mark_run(x) == "102"), None)
    got = check_writes(c, "withdraw")
    want = takeback_then_mark(*ids[-1:])
    report(len(ids) == 2 and b_mark is not None and ids[-1] > b_mark and got == want and not standing(checks)
           and marks(checks)[-1:] == ["103"],
           f"N7     k2 (au), B approves above its mark, then C starts: B's approval {ids[-1:]} above B's mark"
           f" {b_mark}; C's withdraw writes {got} (wanted {want}), approvals that stand"
           f" {shown_checks(standing(checks))} (wanted none), the newest mark's run {marks(checks)[-1:]} (wanted"
           " ['103'])")


def check_n8(report, review):
    """N8, k2 (av): case (a) for A, where A's first read finds its own mark the newest, A makes its POST, and its
    verdict is cancelled before its second read, while B's start job waits: the harness evaluates the group of A's
    verdict and of B's withdraw from the lock file, each with that job's own needs, and, since both give one group with
    cancel-in-progress false, runs B's start job only after A's verdict has ended. B's withdraw then makes one PATCH of
    A's approval to neutral and its mark, so that no approval stands."""
    if review_missing(report, "N8", review, ("lock",)):
        return
    (a, b), checks = run_newest(review, [RUN_A, dict(RUN_B, wanted=("withdraw",))], lambda store, a, b: [
        (a, "verdict", "record"), (b, "withdraw", None), (a, "verdict", "recheck"), (a, "verdict", CANCEL)])
    ids = [c["id"] for c in approvals(checks)]
    got, want = check_writes(b, "withdraw"), takeback_then_mark(*ids[:1])
    groups = [(run["jobs"].get(j) or {}).get("concurrency") for run, j in ((a, "verdict"), (b, "withdraw"))]
    ended = results(a, "verdict")["verdict"]
    report(import_writes(a) == [recorded()] and ended == "cancelled" and got == want and not standing(checks),
           f"N8     k2 (av), A's verdict cancelled after its POST, B's start job asked for before it: the groups of"
           f" A's verdict and B's withdraw {groups}; A writes {shown(import_writes(a))} (wanted verdict's POST), A's"
           f" verdict {ended} (wanted cancelled), B's withdraw writes {got} (wanted {want}), approvals that stand"
           f" {shown_checks(standing(checks))} (wanted none)")


def between_checks_steps(review):
    """The id of whichever of withdraw's two steps that write check runs, the take-back (id takeback) and the mark (id
    mark), comes second in the lock file's step order: k2 (aw) stops withdraw before it, between the two."""
    ids = [st.get("id") for st in (review["lock"]["jobs"].get("withdraw") or {}).get("steps") or []
           if st.get("id") in ("takeback", "mark")]
    assert sorted(ids) == ["mark", "takeback"], f"withdraw has the check-run steps {ids}, not takeback and mark"
    return ids[1]


def check_n9(report, review):
    """N9, k2 (aw): as k2 (aq), where B's start job stops between its two steps that write check runs, which at the
    head is after its PATCH and before its POST of its mark: no approval stands, and A's mark stays the newest mark."""
    if review_missing(report, "N9", review, ("lock",)):
        return
    between = between_checks_steps(review)
    (a, b), checks = run_newest(review, [RUN_A, dict(RUN_B, wanted=("withdraw",))], lambda store, a, b: [
        (a, "verdict", None), (b, "withdraw", between), (b, "withdraw", CANCEL)])
    report(import_writes(a) == [recorded()] and not standing(checks) and marks(checks) == ["101"],
           f"N9     k2 (aw), B's start job stops before its step {between}: B's withdraw writes"
           f" {check_writes(b, 'withdraw')}, approvals that stand {shown_checks(standing(checks))} (wanted none), the"
           f" marks by run {marks(checks)} (wanted ['101'], A's)")


def check_n10(report, review):
    """N10, k2 (ax): the group of withdraw and of verdict in the lock file, each evaluated by the expression evaluator
    with only the outputs of the jobs that the job needs: for a pull request's review run whose resolve step gives the
    number 7 and the head H, both review-state-H; for an issue's run with the number 7 and no head, both
    review-state-7; each with cancel-in-progress false."""
    if review_missing(report, "N10", review, ("lock",)):
        return
    for case, change, want in (
            ("a pull request's review run, number 7, head H", {}, f"review-state-{IMPORT_HEAD}"),
            ("an issue's run, number 7, no head", {"event": "issue_comment", "outputs": resolved("answer", "issue", 7)},
             "review-state-7")):
        run = run_case(review, VERDICT_JOBS, **change)
        got = {j: (run["jobs"].get(j) or {}).get("concurrency") for j in VERDICT_JOBS}
        report(all(g and g["group"] == want and g["cancel-in-progress"] is False for g in got.values()),
               f"N10    k2 (ax), {case}: the job-level concurrency {got} (wanted the group {want!r} with"
               " cancel-in-progress false in both)")


def check_n11(report, review):
    """N11, k2 (ay): pull requests 7 and 8, whose head is the same commit H, with a review run of each, in the order
    that the case asks for: 7's start job takes back; 8's start job and verdict run whole, and 8 passes; 7's start job
    makes its mark; 7's verdict gives a person verdict. The four groups give one value, so the harness runs 7's start
    job whole before 8's jobs: at the end, the one approval on H is 8's, whose run holds the newest mark."""
    if review_missing(report, "N11", review, ("lock",)):
        return
    seven = {"run_id": "107", "validated": [verdict_item("person")]}
    eight = {"run_id": "108", "event": "workflow_dispatch", "outputs": resolved("review", "pull", 8, IMPORT_HEAD),
             "pull": dict(IMPORT_PULL, number=8), "labels": {8: []}}
    (r7, r8), checks = run_newest(review, [seven, eight], lambda store, r7, r8: [
        (r7, "withdraw", "mark"), (r8, "verdict", None), (r7, "withdraw", None), (r7, "verdict", None)])
    stand = [c["external_id"] for c in standing(checks)]
    report(stand == [f"8:{IMPORT_HEAD}"] and marks(checks)[-1:] == ["108"],
           f"N11    k2 (ay), pull requests 7 and 8 on one head: approvals that stand {stand} (wanted ['8:<head>']), the"
           f" marks by run, oldest first {marks(checks)} (wanted 108, 8's, last), all check runs"
           f" {shown_checks(checks)}")


def check_n12(report, review):
    """N12, k2 (az): A's verdict run again alone in a second attempt, which takes withdraw's outputs from the first,
    whose verdict failed at its read of the files: where a newer mark of B stands, it writes nothing; where A's mark is
    still the newest, it writes one approval."""
    if review_missing(report, "N12", review, ("lock",)):
        return
    for case, newer, want in (("a newer mark of B stands", True, []),
                              ("A's mark is still the newest", False, [recorded()])):
        store = CheckRuns()
        try:
            (first,), _ = run_newest(review, [dict(RUN_A, fail=[COMPARE])], lambda s, a: [(a, "verdict", None)],
                                     store=store)
            if newer:
                run_newest(review, [dict(RUN_B, wanted=("withdraw",))], lambda s, b: [(b, "withdraw", None)],
                           store=store)
            given = {j: r for j, r in first["jobs"].items() if j != "verdict"}
            (again,), checks = run_newest(review, [dict(RUN_A, wanted=("verdict",), attempt="2", given=given)],
                                          lambda s, a: [(a, "verdict", None)], store=store)
        finally:
            store.close()
        got, ended = import_writes(again), results(first, "verdict")["verdict"]
        report(got == want and ended == "failure",
               f"N12    k2 (az), A's verdict again alone, {case}: writes {shown(got)} (wanted {shown(want) or 'none'}),"
               f" the first attempt's verdict {ended} (wanted failure), the marks by run {marks(checks)}")


def check_n13(report, review):
    """N13, k2 (ba): an issues run for issue 7: no job makes a call on a check run, and the group of withdraw and of
    verdict each gives review-state-7."""
    if review_missing(report, "N13", review, ("lock",)):
        return
    run = run_case(review, VERDICT_JOBS, event="issues", outputs=resolved("draft", "issue", 7))
    called = [(c["method"], c["endpoint"]) for c in run["calls"]
              if re.search(r"/check-runs(?:/|\?|$)", c["endpoint"])]
    groups = {j: ((run["jobs"].get(j) or {}).get("concurrency") or {}).get("group") for j in VERDICT_JOBS}
    ended = results(run, *VERDICT_JOBS)
    report(not called and groups == dict.fromkeys(VERDICT_JOBS, "review-state-7")
           and set(ended.values()) == {"success"},
           f"N13    k2 (ba), an issues run for issue 7: calls on check runs {called} (wanted none), groups {groups}"
           f" (wanted review-state-7 in both), jobs {ended} (wanted each success)")


def check_n14(report, review):
    """N14, k2 (bb): two heads of pull request 7, the older G and the newer H. A run of H passed, so H holds its mark
    and an approval; then a delayed start job of a run of G runs: it takes back and marks on G alone, its group is
    review-state-G, and the check runs of H do not change."""
    if review_missing(report, "N14", review, ("lock",)):
        return
    older, before = MOVED_HEAD, []
    (a, g), checks = run_newest(review, [RUN_A, {"run_id": "102", "wanted": ("withdraw",),
                                                 "outputs": resolved("review", "pull", 7, older)}],
                                lambda store, a, g: [(a, "verdict", None), lambda: before.extend(store.all()),
                                                     (g, "withdraw", None)])
    on_h = [c for c in checks if c["head_sha"] == IMPORT_HEAD]
    on_g = [(c["name"], c["external_id"]) for c in checks if c["head_sha"] == older]
    group = ((g["jobs"].get("withdraw") or {}).get("concurrency") or {}).get("group")
    got = check_writes(g, "withdraw")
    report(len(standing(before)) == 1 and on_h == [c for c in before if c["head_sha"] == IMPORT_HEAD]
           and got == takeback_then_mark() and on_g == [(MARK_NAME, f"7:{older}:102")]
           and group == f"review-state-{older}",
           f"N14    k2 (bb), a delayed start job of a run of the older head G after a run of H passed: its writes {got}"
           f" (wanted its mark alone), the check runs of G {on_g} (wanted its mark), its group {group!r} (wanted"
           f" 'review-state-G'), the check runs of H {shown_checks(on_h)} (wanted those before it, with one approval)")


def check_n15(report, review):
    """N15, k2 (bc): GitHub runs A's withdraw again with the jobs that need it, in a second attempt after A passed: it
    takes back A's approval, makes a new mark with a higher id than each mark on the head, and gives that mark's id as
    its output; the verdict of that attempt reads it as its own and, as it passes, writes one approval."""
    if review_missing(report, "N15", review, ("lock",)):
        return
    store = CheckRuns()
    try:
        (first,), before = run_newest(review, [RUN_A], lambda s, a: [(a, "verdict", None)], store=store)
        (again,), checks = run_newest(review, [dict(RUN_A, attempt="2")], lambda s, a: [(a, "verdict", None)],
                                      store=store)
    finally:
        store.close()
    earlier = {c["id"] for c in before}
    new = [c["id"] for c in checks if c["name"] == MARK_NAME and c["id"] not in earlier]
    marked = [c["id"] for c in before if c["name"] == MARK_NAME]
    output = (again["jobs"].get("withdraw") or {}).get("outputs", {}).get("mark")
    approval = [c["id"] for c in approvals(before)]
    got, want = check_writes(again, "withdraw"), takeback_then_mark(*approval[:1])
    recorded_again = [w for w in import_writes(again) if w["job"] == "verdict"]
    report(len(new) == 1 and new[0] > max(marked, default=0) and output == str(new[0]) and got == want
           and import_writes(first) == [recorded()] and recorded_again == [recorded()]
           and len(standing(checks)) == 1,
           f"N15    k2 (bc), A's withdraw again with the jobs that need it: its writes {got} (wanted {want}), its new"
           f" marks {new} (wanted one, above the marks before it {marked}), its output mark {output!r} (wanted the"
           f" new mark's id), the second attempt's verdict writes {shown(recorded_again)} (wanted its POST),"
           f" approvals that stand {shown_checks(standing(checks))} (wanted one)")


def check_n16(report, review):
    """N16, k2 (bd): B stops after taking back nothing but before marking; A's still-newest mark permits its approval."""
    if review_missing(report, "N16", review, ("lock",)):
        return
    between = between_checks_steps(review)
    (a, b), checks = run_newest(review, [RUN_A, dict(RUN_B, wanted=("withdraw",))], lambda store, a, b: [
        (a, "withdraw", None), (b, "withdraw", between), (b, "withdraw", CANCEL), (a, "verdict", None)])
    wrote = check_writes(b, "withdraw")
    ended = results(b, "withdraw")["withdraw"]
    report(import_writes(a) == [recorded()] and not wrote and marks(checks) == ["101"]
           and len(standing(checks)) == 1 and ended == "cancelled",
           f"N16    k2 (bd), B stops after taking back nothing and before its mark: B writes {wrote} (wanted none),"
           f" withdraw {ended} (wanted cancelled), marks {marks(checks)} (wanted ['101']); A writes"
           f" {shown(import_writes(a))} (wanted its POST), standing approvals {shown_checks(standing(checks))}"
           " (wanted A's)")


def check_n17(report, review):
    """N17, k2 (be): A's failed jobs rerun without withdraw retain its old mark and cannot take back B's approval."""
    if review_missing(report, "N17", review, ("lock",)):
        return
    store = CheckRuns()
    try:
        (first,), _ = run_newest(review, [dict(RUN_A, agent="failure")],
                                 lambda s, a: [(a, "verdict", None)], store=store)
        (b,), before = run_newest(review, [RUN_B], lambda s, b: [(b, "verdict", None)], store=store)
        given = {j: r for j, r in first["jobs"].items() if j not in ("agent", "detection", "verdict")}
        (again,), checks = run_newest(
            review, [dict(RUN_A, wanted=("verdict",), attempt="2", given=given,
                          validated=[verdict_item("person")])],
            lambda s, a: [(a, "verdict", None)], store=store)
    finally:
        store.close()
    wrote = check_writes(again, "withdraw") + check_writes(again, "verdict")
    retained = again["jobs"]["withdraw"]["outputs"].get("mark")
    original = first["jobs"]["withdraw"]["outputs"].get("mark")
    ended = results(again, "agent", "verdict")
    report(results(first, "agent", "verdict") == {"agent": "failure", "verdict": "skipped"}
           and import_writes(b) == [recorded()] and len(standing(before)) == 1 and marks(before) == ["101", "102"]
           and retained == original and not wrote and checks == before
           and ended == {"agent": "success", "verdict": "success"},
           f"N17    k2 (be), A's failed agent rerun gives person under retained mark {retained!r}"
           f" (wanted {original!r}): writes {wrote} (wanted none), jobs {ended} (wanted each success), marks"
           f" {marks(checks)} (wanted ['101', '102']), standing approvals {shown_checks(standing(checks))}"
           " (wanted B's unchanged)")


def check_n18(report, review):
    """N18: queue max preserves a pending start job and a pending verdict when another job joins the busy group."""
    if review_missing(report, "N18", review, ("lock",)):
        return
    third = {"run_id": "103", "event": "workflow_dispatch", "outputs": resolved("review", "pull", 8, IMPORT_HEAD),
             "pull": dict(IMPORT_PULL, number=8), "labels": {8: []}, "validated": [verdict_item("person")]}
    between = between_checks_steps(review)
    (a, b, c), checks = run_newest(review, [RUN_A, RUN_B, dict(third, wanted=("withdraw",))],
                                   lambda store, a, b, c: [
                                       (a, "verdict", "record"), (b, "withdraw", None), (c, "withdraw", between),
                                       (a, "verdict", "recheck"), (a, "verdict", CANCEL),
                                       (c, "withdraw", CANCEL), (b, "verdict", None)])
    earlier = [x["id"] for x in approvals(checks)][:1]
    wrote = check_writes(b, "withdraw")
    b_verdict = [w for w in import_writes(b) if w["job"] == "verdict"]
    ended = results(b, "withdraw", "verdict")
    report(import_writes(a) == [recorded()] and results(a, "verdict")["verdict"] == "cancelled"
           and wrote == takeback_then_mark(*earlier) and b_verdict == [recorded()]
           and ended == {"withdraw": "success", "verdict": "success"}
           and not check_writes(c, "withdraw") and results(c, "withdraw")["withdraw"] == "cancelled"
           and marks(checks) == ["101", "102"] and len(standing(checks)) == 1
           and standing(checks)[0]["id"] == approvals(checks)[-1]["id"],
           f"N18    two start jobs pending behind A's verdict: B's writes {wrote} (wanted A's take-back then B's mark),"
           f" B's verdict writes {shown(b_verdict)} (wanted its POST), B's jobs {ended} (wanted each success), marks"
           f" {marks(checks)} (wanted ['101', '102']), standing approvals {shown_checks(standing(checks))}"
           " (wanted B's after C stopped without a mark)")

    (a, b, c), checks = run_newest(review, [RUN_A, RUN_B, third], lambda store, a, b, c: [
        (a, "withdraw", None), (c, "withdraw", None), (b, "withdraw", None),
        (a, "verdict", "decide"), (b, "verdict", None), (c, "verdict", None), (a, "verdict", None)])
    got = import_writes(b)
    ended = [results(r, "verdict")["verdict"] for r in (a, b, c)]
    report(not import_writes(a) and not import_writes(c) and got == [recorded()]
           and ended == ["success", "success", "success"] and marks(checks) == ["101", "103", "102"]
           and len(standing(checks)) == 1,
           f"N18    two verdicts pending behind A's verdict, B owns the newest mark: B writes {shown(got)}"
           f" (wanted its POST), verdict results {ended} (wanted each success), marks {marks(checks)}"
           f" (wanted ['101', '103', '102']), standing approvals {shown_checks(standing(checks))} (wanted B's)")


def check_n19(report, review):
    """N19: an invalid retained mark fails before any marks read; the real retained mark still permits approval."""
    if review_missing(report, "N19", review, ("lock",)):
        return
    store = CheckRuns()
    try:
        (first,), _ = run_newest(review, [dict(RUN_A, wanted=("withdraw",))],
                                 lambda s, a: [(a, "withdraw", None)], store=store)
        given = first["jobs"]
        invalid = dict(given, withdraw=dict(given["withdraw"], outputs=dict(given["withdraw"]["outputs"], mark="0")))
        (bad,), _ = run_newest(review, [dict(RUN_A, wanted=("verdict",), attempt="2", given=invalid)],
                               lambda s, a: [(a, "verdict", None)], store=store)
        (base,), checks = run_newest(review, [dict(RUN_A, wanted=("verdict",), attempt="2", given=given)],
                                     lambda s, a: [(a, "verdict", None)], store=store)
    finally:
        store.close()
    read = [c["endpoint"] for c in bad["jobs"]["verdict"].get("calls") or [] if "/check-runs" in c["endpoint"]]
    got, passed = import_writes(bad), import_writes(base)
    ended = results(bad, "verdict")["verdict"]
    report(not got and not read and ended == "failure" and passed == [recorded()] and len(standing(checks)) == 1,
           f"N19    retained mark 0: writes {shown(got)}, check-run reads {read} (wanted neither), verdict {ended}"
           f" (wanted failure); the actual retained mark writes {shown(passed)} (wanted its POST)")


def main():
    failures = 0

    def report(ok, line):
        nonlocal failures
        failures += not ok
        print(("ok   " if ok else "FAIL ") + line)

    workflows = load_all_workflows()

    # Gate checks: ci.yml's gate `ci` needs every job of ci.yml but `prune`, which it sets aside (prune deletes old
    # caches and checks nothing), and passes only when every job it needs succeeded: G1 the case that passes, G3 each
    # case that fails.
    ci, gate, aside = workflows["ci.yml"], "ci", {"prune"}
    jobs_map = ci.get("jobs") or {}
    job = jobs_map.get(gate) or {}
    steps = job.get("steps") or []
    if gate not in jobs_map:
        report(False, f"gate   ci.yml: missing gate job {gate!r}")
    elif not steps:
        report(False, f"gate   ci.yml:{gate} has no steps")
    else:
        step = steps[0]
        need_list = needs_of(job)
        want = set(jobs_map) - {gate} - aside
        jname = job.get("name", gate)
        report(
            set(need_list) == want and job.get("if") == "always()"
            and step.get("env") == {"NEEDS": "${{ toJSON(needs) }}"},
            f"gate   {jname:14} needs {sorted(need_list)} (wanted {sorted(want)}), if {job.get('if')},"
            f" env {step.get('env')}",
        )

        def judge(results):
            needs = {j: {"result": r, "outputs": {}} for j, r in results.items()}
            return subprocess.run(
                ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", step["run"]],
                env=dict(os.environ, NEEDS=json.dumps(needs)),
                capture_output=True, text=True,
            ).returncode

        jobs = sorted(need_list)
        rc = judge(dict.fromkeys(jobs, "success"))
        report(rc == 0, f"G1     {jname:14} every job succeeded{'':24} exit {rc}, wanted 0")
        for other in jobs:
            for result in ("failure", "cancelled", "skipped"):
                rc = judge({j: result if j == other else "success" for j in jobs})
                report(rc != 0, f"G3     {jname:14} {other + ' ' + result:43} exit {rc}, wanted non-zero")

    # The ceiling of ci.yml's lanes, which GitHub cancels when they reach it (G3 `build cancelled` above).
    check_build_ceiling(report, ci)

    # Rows T1, T2, T3, C0, C1, C2, C3, C4, I1 to I11, S1 to S4, W1 to W7, R1 to R22, X1 to X7, V1 to V23, D1 to D9, L1 to L5 and
    # N1 to N19, the job rows through the job runner (H0).
    review = load_review(workflows)
    action = load_action()
    repo_dir, t1, t2 = make_scratch_repo()
    try:
        for label, fn in (
            ("T1", lambda: check_t1(report, workflows)),
            ("T2", lambda: check_t2(report, workflows)),
            ("T3", lambda: check_t3(report, workflows)),
            ("C0", lambda: check_c0(report, workflows, action, repo_dir, (t1, t2))),
            ("C1", lambda: check_c1(report, workflows, action, repo_dir, (t1, t2))),
            ("C2", lambda: check_c2(report, workflows, action, repo_dir, t1, t2)),
            ("C3", lambda: check_c3(report, workflows)),
            ("C4", lambda: check_c4(report, workflows)),
            ("I1", lambda: check_i1(report, workflows.get(ISSUE_REPLY))),
            ("I2", lambda: check_i2(report, workflows.get(ISSUE_REPLY))),
            ("I3", lambda: check_i3(report, workflows.get(ISSUE_REPLY))),
            ("I4", lambda: check_i4(report, workflows.get(ISSUE_REPLY))),
            ("I5", lambda: check_i5(report, workflows.get(ISSUE_REPLY))),
            ("I6", lambda: check_i6(report, workflows.get(ISSUE_REPLY))),
            ("I7", lambda: check_i7(report, workflows.get(ISSUE_REPLY))),
            ("I8", lambda: check_i8(report, workflows.get(ISSUE_REPLY))),
            ("I9", lambda: check_i9(report, workflows.get(ISSUE_REPLY))),
            ("I10", lambda: check_i10(report, workflows.get(ISSUE_REPLY))),
            ("I11", lambda: check_i11(report, workflows.get(ISSUE_REPLY))),
            ("S1", lambda: check_s1(report, workflows.get(REVIEW_START))),
            ("S2", lambda: check_s2(report, workflows.get(REVIEW_START))),
            ("S3", lambda: check_s3(report, workflows.get(REVIEW_START))),
            ("W1", lambda: check_w1(report, review)),
            ("W2", lambda: check_w2(report, review)),
            ("W3", lambda: check_w3(report, review)),
            ("W4", lambda: check_w4(report, review)),
            ("W5", lambda: check_w5(report, review)),
            ("W6", lambda: check_w6(report, review)),
            ("W7", lambda: check_w7(report, review, workflows.get(ISSUE_REPLY))),
            ("R1", lambda: check_r1(report, review)),
            ("R2", lambda: check_r2(report, review)),
            ("R3", lambda: check_r3(report, review)),
            ("R4", lambda: check_r4(report, review)),
            ("R5", lambda: check_r5(report, review)),
            ("R6", lambda: check_r6(report, review)),
            ("R7", lambda: check_r7(report, review)),
            ("R8", lambda: check_r8(report, review)),
            ("R9", lambda: check_r9(report, review)),
            ("R10", lambda: check_r10(report, review)),
            ("R11", lambda: check_r11(report, review)),
            ("R12", lambda: check_r12(report, review)),
            ("R13", lambda: check_r13(report, review)),
            ("R14", lambda: check_r14(report, review)),
            ("R15", lambda: check_r15(report, review)),
            ("R16", lambda: check_r16(report, review)),
            ("R17", lambda: check_r17(report, review)),
            ("R18", lambda: check_r18(report, review)),
            ("R19", lambda: check_r19(report, review)),
            ("R20", lambda: check_r20(report, review)),
            ("R21", lambda: check_r21(report, review)),
            ("R22", lambda: check_r22(report, review)),
            ("X1", lambda: check_x1(report, review)),
            ("X2", lambda: check_x2(report, review)),
            ("X3", lambda: check_x3(report, review)),
            ("X4", lambda: check_x4(report, review)),
            ("X5", lambda: check_x5(report, review)),
            ("X6", lambda: check_x6(report, review)),
            ("X7", lambda: check_x7(report, review)),
            ("V1", lambda: check_v1(report, review)),
            ("V2", lambda: check_v2(report, review)),
            ("V3", lambda: check_v3(report, review)),
            ("V4", lambda: check_v4(report, review)),
            ("V5", lambda: check_v5(report, review)),
            ("V6", lambda: check_v6(report, review)),
            ("V7", lambda: check_v7(report, review)),
            ("V8", lambda: check_v8(report, review)),
            ("V9", lambda: check_v9(report, review)),
            ("V10", lambda: check_v10(report, review)),
            ("V11", lambda: check_v11(report, review)),
            ("V12", lambda: check_v12(report, review)),
            ("V13", lambda: check_v13(report, review)),
            ("V14", lambda: check_v14(report, review)),
            ("V15", lambda: check_v15(report, review)),
            ("V16", lambda: check_v16(report, review)),
            ("V17", lambda: check_v17(report, review)),
            ("V18", lambda: check_v18(report, review)),
            ("V19", lambda: check_v19(report, review)),
            ("V20", lambda: check_v20(report, review)),
            ("V21", lambda: check_v21(report, review)),
            ("V22", lambda: check_v22(report, review)),
            ("V23", lambda: check_v23(report, review)),
            ("D1", lambda: check_d1(report, review)),
            ("D2", lambda: check_d2(report, review)),
            ("D3", lambda: check_d3(report, review)),
            ("D4", lambda: check_d4(report, review)),
            ("D5", lambda: check_d5(report, review)),
            ("D6", lambda: check_d6(report, review)),
            ("D7", lambda: check_d7(report, review)),
            ("D8", lambda: check_d8(report, review)),
            ("D9", lambda: check_d9(report, review)),
            ("L1", lambda: check_l1(report, review)),
            ("L2", lambda: check_l2(report, review)),
            ("L3", lambda: check_l3(report, review)),
            ("L4", lambda: check_l4(report, review)),
            ("L5", lambda: check_l5(report, review)),
            ("N1", lambda: check_n1(report, review)),
            ("N2", lambda: check_n2(report, review)),
            ("N3", lambda: check_n3(report, review)),
            ("N4", lambda: check_n4(report, review)),
            ("N5", lambda: check_n5(report, review)),
            ("N6", lambda: check_n6(report, review)),
            ("N7", lambda: check_n7(report, review)),
            ("N8", lambda: check_n8(report, review)),
            ("N9", lambda: check_n9(report, review)),
            ("N10", lambda: check_n10(report, review)),
            ("N11", lambda: check_n11(report, review)),
            ("N12", lambda: check_n12(report, review)),
            ("N13", lambda: check_n13(report, review)),
            ("N14", lambda: check_n14(report, review)),
            ("N15", lambda: check_n15(report, review)),
            ("N16", lambda: check_n16(report, review)),
            ("N17", lambda: check_n17(report, review)),
            ("N18", lambda: check_n18(report, review)),
            ("N19", lambda: check_n19(report, review)),
        ):
            try:
                fn()
            except Exception as exc:
                report(False, f"{label:6} unexpected error: {exc}")
    finally:
        shutil.rmtree(repo_dir)

    print("\nno failures" if not failures else f"\n{failures} FAILURES")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
