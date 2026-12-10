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
- T2: no workflow but rocq-dev.yml and opam-install.yml starts on schedule, and no job `if:`
  and no `run-name` of review.lock.yml or issue-reply.yml names schedule, each read once it
  exists.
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
  unknown job saves a cache.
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
  cache).
- C4 (prune): checks that the prune jobs of ci.yml and rocq-dev.yml each hold
  `actions: write`, check out no pull-request file, and, run against a stand-in `gh` and
  `.github/cache-prune.sh`, pass the exact lane-and-kind prefixes (without the digest or
  tree) for keys ending in the tested tree.

Job runner (H0), for the rows of issue-reply.yml and of review.lock.yml: `run_jobs` runs the jobs of a workflow that a
case names, each after the jobs it needs, with the results and outputs that the case gives for the jobs it does not run.
It evaluates each job's `if:` against the case's context with the results and outputs of the jobs it needs, and then
each step's `if:` with the outputs of the steps before it; an `if:` that names no status function also needs each of
those jobs, or each step before it, to have succeeded, as GitHub's implied success() does. A job that the case stands
in for (gh-aw's own jobs) gets its `if:` evaluated so, and ends with the result and outputs that the case gives it
without running a step. It runs each `run:` step under `bash --noprofile --norc -eo pipefail`, with its env filled in
by the evaluator, GitHub's variables, files of its own for GITHUB_OUTPUT, GITHUB_STEP_SUMMARY and GITHUB_ENV (whose
variables the steps after it get), and a stand-in `gh` first on PATH. The stand-in answers each endpoint from the case,
fails each call that the case marks to fail, and records each call's method, endpoint, fields, --input body and
GH_TOKEN; `writes` picks the calls that write. The runner stands in for actions/create-github-app-token,
actions/upload-artifact and gh-aw's download of the agent's output; any other `uses:` step in a job that runs fails
the row.

issue-reply.yml (I1 to I5), run with GITHUB_REPOSITORY set to this repository and github.token to a stub:
- I1: on issue 7, which carries waits-on-theorem, a reply with a backtick, $(id), a double and a single quote and two
  lines posts as one comment, byte for byte and with the workflow's token; then one DELETE takes the label off, and no
  other call writes.
- I2: a reply that starts with @ and ends with a newline posts byte for byte, the newline included.
- I3: on an issue without waits-on-theorem, one comment posts, no DELETE follows, and the step exits 0.
- I4: the number `7; id`, `0` or an empty string fails the step before any call.
- I5: the file starts on workflow_dispatch alone, with exactly the inputs number and reply; its run-name is `reply #7`
  for number 7; its permissions are issues: write at the top and no job sets its own; it names no `secrets.`, no
  anthropic and no claude; and its one token is github.token.

review.md and review.lock.yml (W1 to W6), read with yq; each row fails while a file that it reads does not exist:
- W1: one line for each value of review.md's frontmatter that plan task review-workflow lists (name, run-name, on with
  the comment on its branches, roles and no skip-roles, on.permissions, on.steps, jobs.pre-activation.outputs, the
  plain jobs withdraw, verdict and draft with their outputs and needs, if, concurrency, user-rate-limit, permissions,
  engine with the four ids of its auth present, checkout, steps, tools and each key of safe-outputs); and of the lock
  file: gh-aw v1.4.8 and strict in its header, the time limits, no issues: write in conclusion, no ANTHROPIC_API_KEY
  in its manifest, the files that the prompt runtime-imports, each of which exists, the values that the prompt gives
  the model (withdraw's import_key bound late in the agent job), and no `pr merge` and no `Enrollment review`.
- W2: no step checks out a pull request's code: no step checkout-pr, and no actions/checkout whose ref or repository
  comes from a pull request or from workflow_run.head_*.
- W3: each github-token of safe_outputs and conclusion is secrets.GITHUB_TOKEN, and neither names GH_AW_GITHUB_TOKEN.
- W4: the job graph, walked with the job runner, which stands in for each of gh-aw's jobs. With pre_activation's
  output act false, on each of the four events, only pre_activation runs and no gh call is made (k2 (k)). With act true
  and the task answer, activation, withdraw and the agent run, and withdraw makes no call that writes but the label
  calls that R2 gives it (spec version 13).
- W5: only withdraw and verdict have an environment, post, and no job that has one holds id-token: write; review.md
  sets no safe-outputs.environment (k1 (11)).
- W6: verdict needs detection and withdraw, draft needs detection, and the `if:` of each holds gh-aw's detection
  condition; withdraw needs no job that runs after activation and its `if:` holds no detection condition; each of the
  three has timeout-minutes 10; and the agent needs withdraw (k1 (12)).

The step that resolves the item (R1 to R17), the step with the id resolve of pre_activation in review.lock.yml, run by
the job runner as pre_activation with that step alone, on an event as GitHub gives it (the github context, and
GITHUB_REF, GITHUB_REPOSITORY and GITHUB_EVENT_NAME from it), with the stand-in gh answering from fixtures that GitHub
gave on 2026-12-10 (F1 to F10 of the plan), each row reading its outputs:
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
- R8, k2 (k): workflow_dispatch that an account with read starts for a pull request whose author reads write: act false,
  and no later job runs or makes a gh call, a label call included.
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
- R17, k2 (ac): as k2 (ab), with also a successful run `reply #7` whose comment holds both markers: act true.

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
COMPOSITE_USES = "./.github/actions/rocq-lane"
DIGEST_A = "a" * 64
DIGEST_B = "b" * 64
# The most minutes that ci.yml `build` may set as its `timeout-minutes`.
BUILD_TIMEOUT_MAX = 90
# The types of pull_request on which GitHub runs a workflow whose pull_request names none (GitHub's docs, "Events that
# trigger workflows").
DEFAULT_PULL_REQUEST_TYPES = ["opened", "synchronize", "reopened"]
# T2: the only workflows that may start on a schedule, and the workflows of the review, whose job `if:` and `run-name`
# may not name schedule once they exist.
SCHEDULED_WORKFLOWS = ("rocq-dev.yml", "opam-install.yml")
REVIEW_WORKFLOWS = ("review.lock.yml", "issue-reply.yml")
# I1 to I5: the workflow that posts an approved reply, and the token that its rows give as github.token.
ISSUE_REPLY = "issue-reply.yml"
ISSUE_REPLY_TOKEN = "workflow-token-stub"
# W1 to W6: the review workflow, the lock file that gh-aw v1.4.8 compiles from it, and the events it starts on.
REVIEW_MD = os.path.join(WORKFLOWS_DIR, "review.md")
REVIEW_LOCK = "review.lock.yml"
REVIEW_EVENTS = ("workflow_run", "workflow_dispatch", "issues", "issue_comment")
# Any id: the compiled `if:` of activation compares the repository of a workflow_run with github.repository_id.
REPO_ID = 1
# The plain jobs of the frontmatter's `jobs:`, which the job runner runs; W4 stands in for each other job but
# pre_activation. The jobs that run after activation, of which withdraw needs none (k1 (3) and (12)).
PLAIN_JOBS = ("withdraw", "verdict", "draft")
AFTER_ACTIVATION = ("agent", "detection", "safe_outputs", "verdict", "draft", "conclusion")
# The outputs of the step that resolves the item, which jobs.pre-activation.outputs exposes.
RESOLVE_OUTPUTS = ("act", "task", "kind", "number", "head")
# The ids of engine.auth that W1 finds present; it does not read their values, which dispatch://OSSV-1271 gives.
AUTH_IDS = ("federation-rule-id", "organization-id", "service-account-id", "workspace-id")
# The Linux and QEMU that the agent job's step "Gather the Linux and QEMU source" fetches (the base's review.yml), and
# the parts of its script that put them in .review/linux and .review/qemu with each agent file removed.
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
SAFE_OUTPUT_KEYS = ("github-token", "timeout-minutes", "report-failure-as-issue", "report-issues",
                    "submit-pull-request-review", "create-pull-request-review-comment", "add-comment", "add-labels",
                    "remove-labels", "scripts")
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
# The label calls of an item that withdraw makes on every run for an outside item (spec version 13, R2).
LABEL_CALL_RE = re.compile(rf"^repos/{re.escape(REPO)}/issues/[0-9]+/labels(?:/[^/]+)?$")
# H0: the actions that the job runner stands in for, by the part of a step's `uses:` before its `@`. A job that runs a
# step of any other action fails its row, so that a new step cannot pass unseen.
APP_TOKEN_ACTION = "actions/create-github-app-token"
UPLOAD_ACTION = "actions/upload-artifact"
DOWNLOAD_ACTION = "actions/download-artifact"
# gh-aw's download of the agent's output, the one download that the runner stands in for, and the two files that it puts
# in place: the agent's raw tool calls and the output that gh-aw validated.
AGENT_OUTPUT_PATTERN = "{agent,agent-output-fallback}"
AGENT_OUTPUT_FILES = ("safeoutputs.jsonl", "agent_output.json")
# The answer of an endpoint whose call of the stand-in gh fails.
GH_FAIL = object()
# The variables that GitHub sets for each step, and the context that each one comes from.
RUNNER_VARIABLES = (
    ("GITHUB_REPOSITORY", "github.repository"),
    ("GITHUB_EVENT_NAME", "github.event_name"),
    ("GITHUB_REF", "github.ref"),
    ("GITHUB_REF_NAME", "github.ref_name"),
    ("GITHUB_SHA", "github.sha"),
    ("GITHUB_RUN_ID", "github.run_id"),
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
# object a line: the method (null when the call names none), the endpoint, the fields (-f and -F, each as
# [flag, "name=value"]), the --input body (null without --input) and GH_TOKEN (null when it is not set). Then it answers
# from $STAND_IN_GH_API: the file <sha256 of the endpoint>.fail makes the call fail, and <sha256>.json is its answer,
# printed as gh prints it (with --jq, the filter's output). A call that writes and has no answer of its own gets {}; a
# read with no answer fails, so that a case names each endpoint that is read.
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
jq -cn --arg method "$method" --arg endpoint "$endpoint" --argjson fields "$fields_json" \
  --arg has_input "$has_input" --rawfile input "$body" --arg has_token "${GH_TOKEN+1}" --arg token "${GH_TOKEN-}" \
  '{method: (if $method == "" then null else $method end), endpoint: $endpoint, fields: $fields,
    input: (if $has_input == "" then null else $input end), token: (if $has_token == "" then null else $token end)}' \
  >> "$STAND_IN_GH_CALLS"
key=$(printf '%s' "$endpoint" | sha256sum)
key=${key%% *}
if [ -e "$STAND_IN_GH_API/$key.fail" ]; then
  echo "stand-in gh: the call of $endpoint fails, as the case asks" >&2
  exit 1
fi
answer=$STAND_IN_GH_API/$key.json
if [ ! -e "$answer" ]; then
  reads=1
  if [ "$endpoint" != graphql ]; then
    if [ -n "$method" ]; then
      [ "${method^^}" = GET ] || reads=
    elif [ ${#fields[@]} -gt 0 ] || [ -n "$has_input" ]; then
      reads=
    fi
  fi
  [ -z "$reads" ] || { echo "stand-in gh: the case gives no answer for $endpoint" >&2; exit 9; }
  answer=$(mktemp)
  printf '{}' > "$answer"
fi
[ -z "$silent" ] || exit 0
if [ -n "$filter" ]; then jq -r "$filter" "$answer"; else cat "$answer"; fi
"""


def load_yaml(path):
    r = subprocess.run(["yq", "-o=json", ".", path], capture_output=True, text=True, check=True)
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


def call_method(call):
    """The method that gh sends CALL with: the one it names, else POST when it has fields or an --input, else GET."""
    if call["method"]:
        return call["method"].upper()
    return "POST" if call["fields"] or call["input"] is not None else "GET"


def writes(calls):
    """The calls of CALLS that write: each whose method is not GET. A GraphQL query (gh api graphql) reads, though gh
    sends it as a POST."""
    return [c for c in calls if c["endpoint"] != "graphql" and call_method(c) != "GET"]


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
    job of GIVEN counts as done."""
    unknown = sorted(set(jobs) - set(wf.get("jobs") or {}))
    assert not unknown, f"the workflow has no jobs {unknown}"
    pending = [j for j in wf["jobs"] if j in jobs and j not in given]
    done, order = set(given), []
    while pending:
        ready = next((j for j in pending if set(needs_of(wf["jobs"][j])) <= done), None)
        assert ready is not None, f"the jobs {pending} need a job that the case neither runs nor gives"
        order.append(ready)
        done.add(ready)
        pending.remove(ready)
    return order


def run_jobs(wf, ctx, jobs=None, given=None, api=None, agent_output=None, stand_ins=None):
    """H0, the job runner: run the jobs JOBS of the workflow WF (when None, each of its jobs that GIVEN does not hold),
    each after the jobs it needs, as GitHub runs them on the event that CTX describes. CTX holds the contexts that
    evaluate looks up (github.*, inputs.*, secrets.*).

    GIVEN maps each job that the case stands in for, one the runner does not run (gh-aw's agent, say), to its
    {"result": ..., "outputs": {...}}. A job runs when its `if:` holds against CTX with needs.<job>.result and
    needs.<job>.outputs.* of each job it needs, success() true when each of those succeeded and failure() true when one
    failed; else it is skipped. STAND_INS maps each job of JOBS whose `if:` the runner evaluates so but whose steps it
    does not run (gh-aw's own jobs, say) to the {"result": ..., "outputs": {...}} that it ends with when its `if:`
    holds. In a job that runs, a step runs when its `if:` holds against the same context with env.* of the workflow and
    the job, steps.<id>.outputs.* and steps.<id>.outcome of the steps before it, and success() true while no step
    before it failed. A `run:` step runs in the job's own working directory under `bash --noprofile --norc -eo
    pipefail`, with GitHub's variables that CTX gives (RUNNER_VARIABLES), the env of the workflow, the job and the step
    filled in by the evaluator, files of its own for GITHUB_OUTPUT and GITHUB_STEP_SUMMARY, and the stand-in gh first on
    PATH. The job's `outputs:`, filled in, feed the jobs after it.

    API maps each endpoint to the stand-in gh's answer, which it gets as JSON, or to GH_FAIL, which makes the call fail.
    AGENT_OUTPUT maps each name of AGENT_OUTPUT_FILES to the text that gh-aw's download of the agent's output puts in
    place.

    Returns {"jobs": {id: {"result", "outputs", "steps", "calls"}}, "calls", "app_tokens", "artifacts"}: each job of
    GIVEN and of JOBS, with the steps and gh calls of each job that ran; every gh call, in order; the `with:` of each
    app token step; and each artifact uploaded, as {"name", "files"}, with each file's bytes."""
    given, stand_ins = given or {}, stand_ins or {}
    order = job_order(wf, list(wf.get("jobs") or {}) if jobs is None else jobs, given)
    tmp = tempfile.mkdtemp(prefix="test-ci-jobs-")
    try:
        bindir = os.path.join(tmp, "bin")
        api_dir = os.path.join(tmp, "api")
        os.makedirs(bindir)
        os.makedirs(api_dir)
        gh_path = os.path.join(bindir, "gh")
        with open(gh_path, "w", encoding="utf-8") as f:
            f.write(STAND_IN_GH)
        os.chmod(gh_path, os.stat(gh_path).st_mode | stat.S_IXUSR)
        for endpoint, answer in (api or {}).items():
            key = os.path.join(api_dir, hashlib.sha256(endpoint.encode()).hexdigest())
            if answer is GH_FAIL:
                open(key + ".fail", "w").close()
            else:
                with open(key + ".json", "w", encoding="utf-8") as f:
                    json.dump(answer, f)
        run = {"jobs": {j: {"result": g["result"], "outputs": dict(g.get("outputs") or {})} for j, g in given.items()},
               "calls": [], "app_tokens": [], "artifacts": []}
        for jid in order:
            job = wf["jobs"][jid]
            jctx = dict(ctx)
            results = []
            for need in needs_of(job):
                done = run["jobs"][need]
                results.append(done["result"])
                jctx[f"needs.{need}.result"] = done["result"]
                jctx.update({f"needs.{need}.outputs.{k}": v for k, v in done["outputs"].items()})
            jctx.update(success=all(r == "success" for r in results), failure="failure" in results, cancelled=False)
            if not condition_holds(job.get("if"), jctx):
                ran = {"result": "skipped", "outputs": {}, "steps": [], "calls": []}
            elif jid in stand_ins:
                ran = {"result": stand_ins[jid]["result"], "outputs": dict(stand_ins[jid].get("outputs") or {}),
                       "steps": [], "calls": []}
            else:
                ran = _run_job(wf, job, jid, jctx, os.path.join(tmp, "jobs", jid), bindir, api_dir, agent_output, run)
                run["calls"] += ran["calls"]
            run["jobs"][jid] = ran
        return run
    finally:
        shutil.rmtree(tmp)


def _run_job(wf, job, jid, ctx, jobdir, bindir, api_dir, agent_output, run):
    """Run the steps of JOB, the job JID of WF, in JOBDIR for run_jobs; return its result, outputs, steps and gh
    calls."""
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
    ctx = dict(ctx)
    env = {
        "PATH": bindir + ":" + os.environ.get("PATH", ""),
        "HOME": home,
        "TMPDIR": temp,
        "RUNNER_TEMP": temp,
        "RUNNER_OS": "Linux",
        "GITHUB_WORKSPACE": workdir,
        "GITHUB_SERVER_URL": "https://github.com",
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": "/dev/null",
        "STAND_IN_GH_API": api_dir,
        "STAND_IN_GH_CALLS": calls_path,
    }
    env.update({var: as_text(ctx[key]) for var, key in RUNNER_VARIABLES if key in ctx})
    for scope in (wf.get("env"), job.get("env")):
        for k, v in (scope or {}).items():
            env[str(k)] = ctx[f"env.{k}"] = as_text(eval_value(v, ctx))
    steps, failed = [], False
    for n, st in enumerate(job.get("steps") or []):
        ctx.update(success=not failed, failure=failed)
        step = {"id": st.get("id"), "name": st.get("name") or st.get("uses") or "run", "outcome": "skipped",
                "exit": None, "stdout": "", "stderr": "", "summary": "", "outputs": {}}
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
                ok = _stand_in_action(st, ctx, workdir, agent_output, run, step)
            step["outcome"] = "success" if ok else "failure"
            failed = failed or not (ok or truthy(eval_value(st.get("continue-on-error"), ctx)))
        if step["id"]:
            ctx[f"steps.{step['id']}.outcome"] = step["outcome"]
            ctx.update({f"steps.{step['id']}.outputs.{k}": v for k, v in step["outputs"].items()})
    job_outputs = {str(k): interpolate(str(v), ctx) for k, v in (job.get("outputs") or {}).items()}
    return {"result": "failure" if failed else "success", "outputs": job_outputs, "steps": steps,
            "calls": gh_calls(calls_path)}


def _stand_in_action(st, ctx, workdir, agent_output, run, step):
    """Run the stand-in of the `uses:` step ST in WORKDIR for _run_job; return whether it succeeded."""
    action = str(st["uses"]).split("@", 1)[0]
    given = {str(k): eval_value(v, ctx) for k, v in (st.get("with") or {}).items()}
    if action == APP_TOKEN_ACTION:
        run["app_tokens"].append(given)
        step["outputs"] = {"token": "app-token-stub"}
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
    # gh-aw's download of the agent's output: the case's two files.
    if agent_output is None:
        step["stderr"] = "the case gives no agent output to download"
        return False
    dest = os.path.join(workdir, as_text(given.get("path")))
    os.makedirs(dest, exist_ok=True)
    for name in AGENT_OUTPUT_FILES:
        with open(os.path.join(dest, name), "w", encoding="utf-8") as f:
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

    # Any other job in any workflow that saves a cache is unexpected and must fail naming the job.
    unknown = [(fn, jid) for fn, jid in savers if (fn, jid) not in expected]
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
        str(st.get("uses") or "")
        for st in osteps
        if str(st.get("uses") or "").startswith("actions/cache")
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
        dune_cache_env == "disabled" and not cache_steps,
        f"C3     opam-install.yml DUNE_CACHE={dune_cache_env!r} (wanted 'disabled'), actions/cache steps={cache_steps}",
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
    """T2: no workflow but rocq-dev.yml and opam-install.yml starts on schedule, and no job `if:` and no `run-name` of
    review.lock.yml or issue-reply.yml names schedule, each read once it exists."""
    found = sorted(n for n, wf in workflows.items()
                   if "schedule" in normalize_on(wf) and n not in SCHEDULED_WORKFLOWS)
    report(not found, f"T2     no workflow but {' and '.join(SCHEDULED_WORKFLOWS)} starts on schedule (found: {found})")
    for fname in REVIEW_WORKFLOWS:
        wf = workflows.get(fname)
        if wf is None:
            report(True, f"T2     {fname} does not exist yet")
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
            cond = job.get("if")
            if isinstance(cond, bool):
                cond = "true" if cond else "false"
            cond = str(cond or "")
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


# I1: a reply with a backtick, $(id), a double and a single quote, and two lines. Written into the step's script in the
# place of $REPLY, the shell runs $(id), and the comment differs from the reply (the control of k2 (i)).
I1_REPLY = "Thanks for the \"quick\" report: the fix is on `main`, and $(id) stays text.\nIt's in #12."
# I2: a reply that starts with @ and ends with a newline.
I2_REPLY = "@octocat Thanks, this is fixed on main.\n"


def run_issue_reply(wf, number, reply, labels):
    """Run issue-reply.yml, WF, on workflow_dispatch with the inputs NUMBER and REPLY, for an issue that carries
    LABELS."""
    ctx = {"github.event_name": "workflow_dispatch", "github.ref": "refs/heads/main", "github.ref_name": "main",
           "github.repository": REPO, "github.token": ISSUE_REPLY_TOKEN, "inputs.number": number,
           "inputs.reply": reply}
    # F9, the labels of an issue: the shape of
    # `gh api repos/theorem-labs/rocq-linux-process-semantics/issues/162/labels` on 2026-12-10, trimmed to `name`, the
    # one field that the step reads. waits-on-theorem is not a label of the repository yet, so its entry is that shape
    # with that name.
    api = {f"repos/{REPO}/issues/{number}/labels": [{"name": name} for name in labels]}
    return run_jobs(wf, ctx, api=api)


def reply_outcome(run):
    """What the I rows read of RUN: each job's result, the exit code of each step that ran, each call that writes as
    (method, endpoint) with the `body` of its --input and its GH_TOKEN, and the stderr of each step that failed."""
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
        "exits": [s["exit"] for s in steps if s["outcome"] != "skipped"],
        "writes": [(call_method(c), c["endpoint"]) for c in written],
        "bodies": bodies,
        "tokens": [c["token"] for c in written],
        "failed": [s["stderr"].strip() for s in steps if s["outcome"] == "failure"],
    }


def check_i1(report, wf):
    """I1, k2 (i): on issue 7, which carries waits-on-theorem, a reply with a backtick, $(id), quotes and two lines
    posts as one comment, byte for byte and with the workflow's token; then one DELETE takes the label off, and no
    other call writes."""
    if wf is None:
        report(False, f"I1     {ISSUE_REPLY} does not exist")
        return
    got = reply_outcome(run_issue_reply(wf, "7", I1_REPLY, ["review-held", "waits-on-theorem"]))
    want = [("POST", f"repos/{REPO}/issues/7/comments"), ("DELETE", f"repos/{REPO}/issues/7/labels/waits-on-theorem")]
    body = got["bodies"][0] if got["bodies"] else None
    report(
        got["writes"] == want and body == I1_REPLY and set(got["tokens"]) == {ISSUE_REPLY_TOKEN}
        and set(got["jobs"].values()) == {"success"},
        f"I1     issue 7 with waits-on-theorem: writes {got['writes']} (wanted {want}), comment"
        f" {'the reply byte for byte' if body == I1_REPLY else repr(body)} (reply {I1_REPLY!r}), GH_TOKEN"
        f" {got['tokens']} (wanted {ISSUE_REPLY_TOKEN!r}), jobs {got['jobs']}"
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
    """I3: on an issue without waits-on-theorem, one comment posts, no DELETE follows, and the step exits 0."""
    if wf is None:
        report(False, f"I3     {ISSUE_REPLY} does not exist")
        return
    got = reply_outcome(run_issue_reply(wf, "7", I1_REPLY, ["review-held"]))
    want = [("POST", f"repos/{REPO}/issues/7/comments")]
    report(
        got["writes"] == want and got["exits"] == [0] and set(got["jobs"].values()) == {"success"},
        f"I3     issue 7 without waits-on-theorem: writes {got['writes']} (wanted {want}), step exits {got['exits']}"
        f" (wanted [0]), jobs {got['jobs']}" + (f", failed steps: {got['failed']}" if got["failed"] else ""),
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
    """I5: issue-reply.yml starts on workflow_dispatch alone, with exactly the inputs number and reply; its run-name is
    `reply #7` for number 7; its permissions are issues: write at the top and no job sets its own; it names no
    `secrets.`, no anthropic and no claude; and its one token is github.token."""
    if wf is None:
        report(False, f"I5     {ISSUE_REPLY} does not exist")
        return
    with open(os.path.join(WORKFLOWS_DIR, ISSUE_REPLY), encoding="utf-8") as f:
        text = f.read()
    on = normalize_on(wf)
    dispatch = on.get("workflow_dispatch")
    inputs = sorted((dispatch.get("inputs") or {}) if isinstance(dispatch, dict) else [])
    run_name = interpolate(str(wf.get("run-name") or ""), {"inputs.number": "7"})
    top = wf.get("permissions")
    widened = sorted(jid for jid, job in (wf.get("jobs") or {}).items()
                     if not isinstance(job, dict) or "permissions" in job)
    named = [word for word in ("secrets.", "anthropic", "claude") if word in text.lower()]
    tokens = [e.strip() for e in re.findall(r"\$\{\{(.*?)\}\}", text) if "token" in e.lower()]
    report(
        sorted(on) == ["workflow_dispatch"] and inputs == ["number", "reply"] and run_name == "reply #7"
        and top == {"issues": "write"} and not widened and not named and tokens == ["github.token"],
        f"I5     {ISSUE_REPLY}: on {sorted(on)} with inputs {inputs} (wanted workflow_dispatch alone, with number and"
        f" reply), run-name {run_name!r} for number 7 (wanted 'reply #7'), permissions {top!r} (wanted issues: write),"
        f" jobs that set permissions {widened} (wanted none), names {named} (wanted none of secrets., anthropic and"
        f" claude), tokens {tokens} (wanted ['github.token'])",
    )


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
    pull request, or item 7, with the values that the run-name and the compiled `if:` of each job read."""
    ctx = {"github.event_name": event, "github.ref": "refs/heads/main", "github.ref_name": "main",
           "github.repository": REPO, "github.repository_id": REPO_ID, "github.run_id": "99", "github.actor": "octocat"}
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
    """review.md and review.lock.yml as W1 to W6 read them: {"front": the frontmatter of review.md, read with yq,
    "front_text": its text, "body": the prompt below it, "lock": review.lock.yml as WORKFLOWS holds it, "lock_text": its
    text}. Each part of a file that does not exist, or of review.md without a frontmatter, is None."""
    review = dict.fromkeys(("front", "front_text", "body", "lock_text"))
    review["lock"] = workflows.get(REVIEW_LOCK)
    if os.path.isfile(REVIEW_MD):
        with open(REVIEW_MD, encoding="utf-8") as f:
            parts = re.fullmatch(r"---\n(.*?\n)---\n(.*)", f.read(), re.S)
        if parts:
            review["front_text"], review["body"] = parts.groups()
            r = subprocess.run(["yq", "--front-matter=extract", "-o=json", ".", REVIEW_MD],
                               capture_output=True, text=True, check=True)
            review["front"] = json.loads(r.stdout)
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
    """W1, R1's inventory: one line for each value of review.md's frontmatter that plan task review-workflow lists, the
    frontmatter needs, and of review.lock.yml: its header, its time limits, conclusion's permissions, its manifest of
    secrets, the runtime imports of the prompt and what the prompt gives the model, and no merge."""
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
    value("on.workflow_run", on.get("workflow_run"),
          {"workflows": ["CI"], "types": ["completed"], "branches": ["a?**"]})
    comment = branches_comment(review["front_text"])
    report(BRANCHES_SAYS in comment and BRANCHES_DECISION in comment,
           f"W1     the comment on on.workflow_run.branches says that {BRANCHES_SAYS}: {BRANCHES_SAYS in comment},"
           f" and links {BRANCHES_DECISION}: {BRANCHES_DECISION in comment}")
    value("on.issues", on.get("issues"), {"types": ["opened"]})
    value("on.issue_comment", on.get("issue_comment"), {"types": ["created"]})
    dispatch = on.get("workflow_dispatch")
    value("the inputs of on.workflow_dispatch", sorted((dispatch.get("inputs") or {}) if isinstance(dispatch, dict)
                                                       else []), ["number"])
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
    want_jobs = {
        "withdraw": {"needs": ["activation", "pre_activation"], "runs-on": "ubuntu-latest", "environment": "post",
                     "timeout-minutes": 10, "permissions": {"checks": "read", "issues": "write"}},
        "verdict": {"needs": ["agent", "detection", "withdraw"], "runs-on": "ubuntu-latest", "environment": "post",
                    "timeout-minutes": 10, "permissions": {"pull-requests": "read"}},
        "draft": {"needs": ["agent", "detection"], "runs-on": "ubuntu-latest", "environment": None,
                  "timeout-minutes": 10, "permissions": {"issues": "read"}},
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
    report({"detection", "withdraw"} <= needs["verdict"] and "detection" in needs["draft"]
           and not needs["withdraw"] & set(AFTER_ACTIVATION),
           f"W1     frontmatter needs: verdict {sorted(needs['verdict'])} (wanted detection and withdraw among them),"
           f" draft {sorted(needs['draft'])} (wanted detection among them), withdraw {sorted(needs['withdraw'])}"
           " (wanted no job that runs after activation)")
    value("if", front.get("if"), "needs.pre_activation.outputs.act == 'true'")
    value("concurrency", front.get("concurrency"), {
        "group": "review-${{ github.event.workflow_run.head_sha || github.event.issue.number || inputs.number }}",
        "cancel-in-progress": False, "queue": "max"})
    value("user-rate-limit", front.get("user-rate-limit"),
          {"max-runs-per-window": 10, "window": 180, "events": ["issues", "issue_comment"]})
    value("permissions", front.get("permissions"), {"contents": "read", "pull-requests": "read", "issues": "read",
                                                    "actions": "read", "checks": "read", "id-token": "write"})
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
          {"min-integrity": "none", "toolsets": ["context", "repos", "issues", "pull_requests", "actions"]})
    value("tools.bash", tools.get("bash"), ["cat", "grep", "ls", "head", "tail", "wc", "sort", "uniq"])
    value("tools.cli-proxy", tools.get("cli-proxy"), False)
    value("the tools (no edit)", sorted(tools), ["bash", "cli-proxy", "github"])
    value("safe-outputs.environment", safe.get("environment"), None)
    value("safe-outputs.github-token", safe.get("github-token"), "${{ secrets.GITHUB_TOKEN }}")
    value("safe-outputs.timeout-minutes", safe.get("timeout-minutes"), 15)
    value("safe-outputs.report-failure-as-issue", safe.get("report-failure-as-issue"), False)
    value("safe-outputs.report-issues", safe.get("report-issues"), False)
    value("safe-outputs.submit-pull-request-review", safe.get("submit-pull-request-review"),
          {"allowed-events": ["COMMENT"], "target": "*"})
    value("safe-outputs.create-pull-request-review-comment", safe.get("create-pull-request-review-comment"),
          {"max": 100, "target": "*"})
    value("safe-outputs.add-comment", safe.get("add-comment"), {"target": "*", "max": 1})
    value("safe-outputs.add-labels", safe.get("add-labels"),
          {"allowed": ["waits-on-author", "waits-on-theorem"], "create-if-missing": True, "target": "*"})
    value("safe-outputs.remove-labels", safe.get("remove-labels"),
          {"allowed": ["waits-on-author", "waits-on-theorem", "review-held"], "target": "*"})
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


def check_w4(report, review):
    """W4, k2 (k), the job graph of review.lock.yml: with pre_activation's output act false, on each event, only
    pre_activation runs and no gh call is made. With act true and the task answer, activation, withdraw and the agent
    run, and withdraw makes no call that writes but the label calls of R2 (spec version 13)."""
    if review_missing(report, "W4", review, ("lock",)):
        return
    lock = review["lock"]
    stand_ins = gh_aw_stand_ins(lock)
    stop = dict.fromkeys(RESOLVE_OUTPUTS, "")
    for event in REVIEW_EVENTS:
        pre = {"result": "success", "outputs": dict(stop, activated="true", act="false")}
        run = run_jobs(lock, review_context(event), given={"pre_activation": pre}, stand_ins=stand_ins)
        ran = sorted(j for j, r in run["jobs"].items() if r["result"] != "skipped")
        report(ran == ["pre_activation"] and not run["calls"],
               f"W4     act false on {event}: jobs that run {ran} (wanted pre_activation alone), gh calls"
               f" {len(run['calls'])} (wanted none)")
    # Activation, withdraw and the agent, with each job that they need, however the compile orders them.
    pre = {"result": "success", "outputs": dict(stop, activated="true", act="true", task="answer", kind="issue",
                                                number="7")}
    wanted = ("activation", "withdraw", "agent")
    jobs, todo = set(), list(wanted)
    while todo:
        jid = todo.pop()
        if jid not in jobs and jid != "pre_activation" and jid in (lock.get("jobs") or {}):
            jobs.add(jid)
            todo += needs_of(lock["jobs"][jid])
    run = run_jobs(lock, review_context("issue_comment"), jobs=sorted(jobs), given={"pre_activation": pre},
                   stand_ins=stand_ins)
    results = {j: (run["jobs"].get(j) or {"result": "missing"})["result"] for j in wanted}
    written = [(call_method(c), c["endpoint"]) for c in writes((run["jobs"].get("withdraw") or {}).get("calls", []))
               if not LABEL_CALL_RE.match(c["endpoint"])]
    report(set(results.values()) == {"success"} and not written and not run["artifacts"],
           f"W4     act true, task answer, on issue_comment: {results} (wanted each success), withdraw's calls that"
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
    """W6, k1 (12), in review.lock.yml: verdict needs detection and withdraw, draft needs detection, and the `if:` of
    each holds gh-aw's detection condition; withdraw needs no job that runs after activation and its `if:` holds no
    detection condition; each of the three has timeout-minutes 10; the agent needs withdraw."""
    if review_missing(report, "W6", review, ("lock",)):
        return
    jobs = review["lock"].get("jobs") or {}
    for jid, want_needs, guarded in (("verdict", {"detection", "withdraw"}, True), ("draft", {"detection"}, True),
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


# R1 to R17: the step "Resolve the item" of pre_activation in review.lock.yml. Its rows give it this stub as
# github.token, and R16 reads that each gh call carries it.
RESOLVE_TOKEN = "github-token-stub"
# The lists that the step reads, as it names them: the open pull requests, and the successful runs of issue-reply.yml.
OPEN_PULLS = f"repos/{REPO}/pulls?state=open&per_page=100"
REPLY_RUNS = f"repos/{REPO}/actions/workflows/issue-reply.yml/runs?status=success&per_page=100"
# The outputs of the step when the run acts on nothing.
STOPPED = {"act": "false", "task": "", "kind": "", "number": "", "head": ""}
# The ref of a run that acts: the branch main of this repository.
MAIN_REF = "refs/heads/main"

# F1 and F2, the permission of an account on this repository: `gh api
# repos/theorem-labs/rocq-linux-process-semantics/collaborators/<login>/permission` on 2026-12-10 for octocat,
# cbarraford, Robertboy18 and sjawhar, and (F2) for sjawhar-agent%5Bbot%5D, trimmed to permission, which the step reads,
# and role_name. The collaborators of this repository (`gh api --paginate
# 'repos/theorem-labs/rocq-linux-process-semantics/collaborators?per_page=100'`, the same day) hold no role write or
# maintain, so the entries of a-writer and a-maintainer are that shape with the values that GitHub documents ("Get
# repository permissions for a user" in its REST docs): the permission write for the role write, and for the role
# maintain the permission write too.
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
# 'repos/theorem-labs/rocq-linux-process-semantics/pulls?state=open&per_page=100'` on 2026-12-10, trimmed to number,
# state, user (login, type), head (sha, ref, repo.full_name) and base.ref. Each is of a GitHub App and from a branch of
# this repository.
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
# 'repos/theorem-labs/oss-verify/pulls?state=all&head=cbarraford:odin/add-thornode&per_page=100'` on 2026-12-10,
# trimmed as F3. It is a pull request of oss-verify; in the rows it is an outside pull request of this repository.
FORK_PULL = {"number": 59, "state": "open", "user": {"login": "cbarraford", "type": "User"},
             "head": {"sha": "246f1ef33a0303862f9768e13f4a124fc5972159", "ref": "odin/add-thornode",
                      "repo": {"full_name": "cbarraford/oss-verify"}},
             "base": {"ref": "main"}}
FORK_HEAD = FORK_PULL["head"]["sha"]
# F4, one pull request: `gh api repos/theorem-labs/rocq-linux-process-semantics/pulls/68` on 2026-12-10, trimmed to
# number and head.sha, which the step reads. Pull request 59 is that shape with the head of FORK_PULL.
F4_PULLS = {
    68: {"number": 68, "head": {"sha": "ff93722ab295dd74bdc4666008d86ccccf5f5a69"}},
    59: {"number": 59, "head": {"sha": FORK_HEAD}},
}
# F6, a run of a fork's pull request that lists no pull request: `gh api
# repos/theorem-labs/oss-verify/actions/runs/44245928666` on 2026-12-10, trimmed to id, event, head_sha, head_branch,
# head_repository.full_name and pull_requests. In the rows it is a run of this repository's CI.
F6_FORK_RUN = {"id": 44245928666, "event": "pull_request", "head_sha": FORK_HEAD, "head_branch": "odin/add-thornode",
               "head_repository": {"full_name": "cbarraford/oss-verify"}, "pull_requests": []}
# And a run of CI on a push to main: `gh api
# 'repos/theorem-labs/rocq-linux-process-semantics/actions/runs?event=push&branch=main&per_page=1'` on 2026-12-10,
# trimmed the same way.
F6_PUSH_RUN = {"id": 48379197718, "event": "push", "head_sha": "1f75be806829420651c007d13be3b3b68d373b54",
               "head_branch": "main", "head_repository": {"full_name": REPO}, "pull_requests": []}
# F7, an issue and a pull request as issues: `gh api repos/theorem-labs/rocq-linux-process-semantics/issues/<n>` on
# 2026-12-10 for 7, 125 and 68, trimmed to number, state, user (login, type) and the key pull_request, whose presence
# the step reads. Issue 7 is an outside issue and closed; the rows that need an open outside issue take it with the
# state open. Pull request 59 as an issue is the shape of 68 with the values of FORK_PULL.
F7_ISSUE_7 = {"number": 7, "state": "closed", "user": {"login": "Robertboy18", "type": "User"}}
F7_ISSUE_125 = {"number": 125, "state": "open", "user": {"login": "sjawhar-agent[bot]", "type": "Bot"}}
F7_PULL_68 = {"number": 68, "state": "open", "user": {"login": "sjawhar-agent[bot]", "type": "Bot"},
              "pull_request": {"url": f"https://api.github.com/repos/{REPO}/pulls/68"}}
OPEN_ISSUE_7 = dict(F7_ISSUE_7, state="open")
PULL_59 = {"number": 59, "state": "open", "user": FORK_PULL["user"],
           "pull_request": {"url": f"https://api.github.com/repos/{REPO}/pulls/59"}}
# F8, a comment that gh-aw posted: `gh api 'repos/github/gh-aw/issues/comments?sort=created&direction=desc&per_page=100'
# --jq '[.[] | select(.user.login == "github-actions[bot]")]'` on 2026-12-10 gave 94 comments of github-actions[bot],
# not filtered by a marker: 70 hold `<!-- gh-aw-agentic-workflow:`, 59 `<!-- gh-aw-execution:` (each of the 59 holds
# both) and 2 `<!-- gh-aw-workflow-id:`. This is the newest of them, whose visible footer says gh-aw generated it,
# trimmed to id, user (login, type) and its whole body.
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
# 'repos/theorem-labs/rocq-linux-process-semantics/issues/7/comments?per_page=100'` on 2026-12-10, trimmed as F8, with
# each body cut to its first line; neither whole body holds a marker of gh-aw. They are of GitHub Apps but
# github-actions[bot].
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
# The issues of the successful runs of issue-reply.yml that each case has unless it says otherwise: issues but 7, one of
# whose numbers starts with 7.
OTHER_REPLIES = (8, 70)


def reply_runs(*numbers):
    """The successful runs of issue-reply.yml, one titled `reply #<n>` for each n of NUMBERS: the shape of `gh api
    'repos/theorem-labs/rocq-linux-process-semantics/actions/workflows/ci.yml/runs?status=success&per_page=1'` on
    2026-12-10, trimmed to total_count and to display_title, which the step reads, and conclusion. issue-reply.yml has
    no run before this change merges (on 2026-12-10 the read of its runs answered 404), so each run is that shape with
    the run-name of issue-reply.yml as display_title."""
    return {"total_count": len(numbers),
            "workflow_runs": [{"display_title": f"reply #{n}", "conclusion": "success"} for n in numbers]}


def run_event(run):
    """The payload of a workflow_run event whose workflow_run is RUN, the run object of F6 (F10)."""
    return {"action": "completed", "workflow_run": run}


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
    issue with the comments COMMENTS; and the successful runs of issue-reply.yml for the issues RUNS."""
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
           "github.token": RESOLVE_TOKEN}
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


def walk_review(review, ctx, outputs, jobs=None):
    """Run the jobs JOBS of review.lock.yml (when None, each job after pre_activation) with the job runner on the event
    of CTX, after pre_activation ends with the outputs OUTPUTS of the resolve step, standing in for gh-aw's jobs as W4
    does. Returns the jobs that ran, pre_activation among them, and the run."""
    pre = {"result": "success", "outputs": dict(outputs, activated="true")}
    run = run_jobs(review["lock"], ctx, jobs=jobs, given={"pre_activation": pre},
                   stand_ins=gh_aw_stand_ins(review["lock"]))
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
    """R8, k2 (k): workflow_dispatch that octocat, who reads read, starts for pull request 59 when its author, a-writer,
    reads write: act false; and with those outputs no job after pre_activation runs and no gh call is made, a label
    call included."""
    if review_missing(report, "R8", review, ("lock",)):
        return
    got = run_resolve(review, "workflow_dispatch", dispatch_event(59), resolve_api(items=[by(PULL_59, "a-writer")]),
                      actor="octocat")
    ran, run = walk_review(review, got["ctx"], got["outputs"])
    report_resolve(report, "R8", "k2 (k), workflow_dispatch that octocat (read) starts for pull request 59, whose"
                   " author a-writer reads write", got, STOPPED, ran == ["pre_activation"] and not run["calls"],
                   f"; then jobs that run {ran} (wanted pre_activation alone), gh calls {len(run['calls'])} (wanted"
                   " none)")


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
        reads = [c["endpoint"] for c in got["calls"] if call_method(c) == "GET"]
        broken = []
        for endpoint in reads:
            failed = run_resolve(review, event, payload, {**api, endpoint: GH_FAIL}, actor=actor)
            broken.append((endpoint.removeprefix(f"repos/{REPO}/"), failed["exit"], failed["outputs"].get("act")))
        acts = got["exit"] == 0 and got["outputs"].get("act") == "true"
        report(acts and bool(reads) and all(e not in (0, None) and a != "true" for _, e, a in broken),
               f"R16    {case}: {show(got['outputs'])}, exit {got['exit']} (wanted act=true, exit 0); each of its reads"
               f" failing in turn gives (read, exit, act) {broken} (wanted a non-zero exit and no act=true for each)")
    report(tokens == {RESOLVE_TOKEN},
           f"R16    GH_TOKEN of the step's gh calls: {sorted(tokens, key=str)} (wanted [{RESOLVE_TOKEN!r}],"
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
    """R17, k2 (ac): as k2 (ab), with also a successful run `reply #7` of issue-reply.yml whose comment holds both
    markers: act true."""
    if review_missing(report, "R17", review, ("lock",)):
        return
    api = resolve_api(items=[OPEN_ISSUE_7], comments=GH_AW_ONLY + [MARKED_REPLY], runs=OTHER_REPLIES + (7,))
    got = run_resolve(review, "issue_comment", comment_event(OPEN_ISSUE_7, "Robertboy18"), api, actor="Robertboy18")
    report_resolve(report, "R17", "k2 (ac), as k2 (ab) with also a successful run `reply #7` whose comment holds both"
                   " markers", got, resolved("answer", "issue", 7))


#: workflow file -> (the workflow, its gate job, the jobs its gate does not need)
WORKFLOWS = {
    # `prune` runs outside the gate: it deletes old caches and checks nothing.
    "ci.yml": (load("ci.yml"), "ci", {"prune"}),
}


def main():
    failures = 0

    def report(ok, line):
        nonlocal failures
        failures += not ok
        print(("ok   " if ok else "FAIL ") + line)

    # Gate checks: each gate needs every job of its workflow but those set aside, and passes only when every job it
    # needs succeeded. ci.yml's cases keep their labels: G1 the case that passes, G3 each case that fails.
    for name, (wf, gate, aside) in WORKFLOWS.items():
        jobs_map = wf.get("jobs") or {}
        if gate not in jobs_map:
            report(False, f"gate   {name}: missing gate job {gate!r}")
            continue
        job = jobs_map[gate]
        want = set(jobs_map) - {gate} - aside
        steps = job.get("steps") or []
        if not steps:
            report(False, f"gate   {name}:{gate} has no steps")
            continue
        step = steps[0]
        raw_needs = job.get("needs") or []
        need_list = [raw_needs] if isinstance(raw_needs, str) else list(raw_needs)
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

        g1, g3 = ("G1     ", "G3     ") if name == "ci.yml" else ("", "")
        jobs = sorted(need_list)
        rc = judge(dict.fromkeys(jobs, "success"))
        report(rc == 0, f"{g1}{jname:14} every job succeeded{'':24} exit {rc}, wanted 0")
        for other in jobs:
            for result in ("failure", "cancelled", "skipped"):
                rc = judge({j: result if j == other else "success" for j in jobs})
                report(rc != 0, f"{g3}{jname:14} {other + ' ' + result:43} exit {rc}, wanted non-zero")

    # The ceiling of ci.yml's lanes, which GitHub cancels when they reach it (G3 `build cancelled` above).
    check_build_ceiling(report, WORKFLOWS["ci.yml"][0])

    # Rows T1, T2, T3, C0, C1, C2, C3, C4, I1 to I5, W1 to W6 and R1 to R17, the job rows through the job runner (H0).
    workflows = load_all_workflows()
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
            ("W1", lambda: check_w1(report, review)),
            ("W2", lambda: check_w2(report, review)),
            ("W3", lambda: check_w3(report, review)),
            ("W4", lambda: check_w4(report, review)),
            ("W5", lambda: check_w5(report, review)),
            ("W6", lambda: check_w6(report, review)),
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
