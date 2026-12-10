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

ci.yml's `checks` job runs this file, so a change that breaks a case fails `CI`.

    python3 .github/test_ci.py        from any directory; prints each case.

No network is used. Needs python3, bash, git, jq and yq (mikefarah's, as GitHub's runners have).
"""
import fnmatch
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


def evaluate(expression, ctx):
    """A GitHub Actions expression, with or without ${{ }}, as GitHub evaluates it for what these tests need: string,
    whole number, boolean and null literals, contexts looked up whole in ctx (a missing one is null), == and !=
    (strings compared without case), !, && and || (which give an operand, not a boolean), parentheses, and the
    functions endsWith, format, cancelled, failure and always. ctx["cancelled"] is cancelled()'s answer and
    ctx["failure"] is failure()'s (each False when absent)."""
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
            if t == "format":
                return re.sub(r"\{(\d+)\}", lambda m: "" if args[1 + int(m.group(1))] is None
                              else str(args[1 + int(m.group(1))]), args[0])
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
    """A string with ${{ }} expressions in it, as GitHub fills it in (a concurrency group, say): a null is empty."""
    return re.sub(r"\$\{\{(.*?)\}\}", lambda m: "" if (v := evaluate(m.group(1), ctx)) is None else str(v), text)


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
            secret = "secrets" in json.dumps(job)
            if not cond or can_be_true(cond, fork):
                ran[fname].add(jid)
                read_only = isinstance(permissions, dict) and all(v in ("read", "none") for v in permissions.values())
                report(read_only and not secret,
                       f"T3     {fname}:{jid} can run on a fork's pull request: permissions {permissions!r} (wanted"
                       f" read or none), reads a secret: {secret}")
            elif can_be_true(cond, own):
                id_token = "id-token" in json.dumps(permissions)
                report(not secret and not id_token,
                       f"T3     {fname}:{jid} runs on a pull request of a branch of this repository alone: permissions"
                       f" {permissions!r}, reads a secret: {secret}, id-token: {id_token}")
    ci_ran = sorted(ran.get("ci.yml", ()))
    report("build" in ci_ran and "prune" not in ci_ran,
           f"T3     ci.yml on a fork's pull request runs build and not prune (runs {ci_ran})")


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

    # Rows T1, T2, T3, C0, C1, C2, C3, C4.
    workflows = load_all_workflows()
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
