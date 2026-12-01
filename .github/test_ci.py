#!/usr/bin/env python3
"""Tests of the workflows under .github/workflows/, the composite action
.github/actions/rocq-lane/action.yml, and tests/extraction/dune, run as committed.

Gate jobs:
- review-tests.yml (`Review tests`): runs always, needs every job of its workflow, reads
  their results, passes when every job succeeded and fails when any failed, was cancelled
  or was skipped.
- ci.yml (`CI`), rows G1 and G3: runs always, needs every job except `prune` and `cache`,
  reads `NEEDS` and `EVENT`. G1: with `EVENT=pull_request`, `checks` and `build` succeeded
  passes. G3: with `EVENT=pull_request`, each other result (failure, cancelled, skipped) of
  each needed job fails; with `EVENT` in {push, workflow_dispatch, schedule}, the gate fails.

Shard runner of review-tests.yml:
The job of test_review.py runs in 2 shards, each its tests in parallel processes
(.github/parallel_tests.py). Its step runs here in each shard with a test file of four
tests in the place of test_review.py. Together the shards must run each test once. A
shard's step must pass when none of its tests fails. When a test fails, that step must fail
and list each of its tests that failed, whichever process ran it, and every other test must
still run.

Caching, scheduling and extraction rows (C0 to C4, C6):
- C0 (R1 inventory): reads every workflow under .github/workflows/ and
  .github/actions/rocq-lane/action.yml, lists every job that compiles Rocq, and checks that
  every listed job other than opam-install.yml's restores a dune cache whose key ends in a
  git tree from `git rev-parse`.
- C1 (R1 saves): evaluates each workflow's `on:`, job `if:`, caller `save:` input, and
  composite save `if:` across push (main and other branch), pull_request (this repo and
  fork), workflow_dispatch (person, bot, and person re-run of bot), and schedule. Checks
  that ci.yml `build` saves only `-pr-` on a pull request from this repo, dune-cache.yml
  saves only `-main-` on schedule and bot-only workflow_dispatch, rocq-dev.yml saves only
  on schedule, nothing saves on a fork's pull request, and no unknown job saves a cache.
- C2 (R1 keys): runs the composite action's `keys` step in a two-commit scratch git repo
  for each caller matrix pair and save/event combination; checks that only the `keys` step
  holds literal `dune-` keys, that restore-base/restore-pr/save keys, prefixes and paths
  match the contract, that ci.yml `build` and dune-cache.yml agree on their matrices and
  base prefixes, and that `build` checks out with `fetch-depth: 2`.
- C3 (R3 and R4 triggers and opam-install): checks ci.yml has no workflow_dispatch, dev
  lane or opam install job; rocq-dev.yml and opam-install.yml trigger only on one schedule;
  dune-cache.yml triggers only on workflow_dispatch and one schedule; no workflow depends on
  any of the three; and opam-install.yml matches the contract (OCaml 5.3, opam pin add,
  `Use the installed packages` verbatim from 42659b1, `DUNE_CACHE: disabled`, no cache).
- C4 (prune): checks each prune job holds `actions: write`, checks out no pull-request
  file, and runs its prune script against a stand-in `gh` and `.github/cache-prune.sh` to
  confirm the exact prefixes passed for keys ending in the tested tree.
- C6 (extraction checks): parses tests/extraction/dune and checks that both
  `checked_input_smoke.passed` and `checked_isa_smoke.passed` run
  `tools/extraction_smoke.sh` with `--theories %{project_root}/theories` and their check
  name, with the required deps.

ci.yml's `checks` job runs this file, so a change that breaks a case fails `CI`.

    python3 .github/test_ci.py        from any directory; prints each case.

No network is used. Needs python3, bash, git, jq and yq (mikefarah's, as GitHub's runners have).
"""
import fnmatch
import importlib.util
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
EXTRACTION_DUNE = os.path.join(ROOT, "tests", "extraction", "dune")

# A test file of the tests test_a to test_d: each test whose letter the variable FAILING names fails.
SAMPLE = '''import os
import unittest


class T(unittest.TestCase):
    def check(self, letter):
        self.assertNotIn(letter, os.environ["FAILING"].split(","), "named in FAILING")

    def test_a(self):
        self.check("a")

    def test_b(self):
        self.check("b")

    def test_c(self):
        self.check("c")

    def test_d(self):
        self.check("d")


if __name__ == "__main__":
    unittest.main()
'''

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
BOT = "github-actions[bot]"
COMPOSITE_USES = "./.github/actions/rocq-lane"

# Commands or actions that identify a job compiling Rocq (R1's class).
COMPILE_RUN_RE = re.compile(
    r"\b(?:dune\s+build|dune\s+rules|opam\s+pin\s+add|rocq\s+c(?:ompile)?|rocq-remote\s+build)\b"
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
        "github.actor": "alice",
        "github.triggering_actor": "alice",
        "github.event.repository.default_branch": "main",
    }),
    ("push-other", {
        "github.event_name": "push",
        "github.ref": "refs/heads/feature",
        "github.ref_name": "feature",
        "github.repository": REPO,
        "github.actor": "alice",
        "github.triggering_actor": "alice",
        "github.event.repository.default_branch": "main",
    }),
    ("pr-repo", {
        "github.event_name": "pull_request",
        "github.ref": "refs/pull/42/merge",
        "github.ref_name": "42/merge",
        "github.base_ref": "main",
        "github.head_ref": "feature",
        "github.repository": REPO,
        "github.actor": "alice",
        "github.triggering_actor": "alice",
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
        "github.actor": "alice",
        "github.triggering_actor": "alice",
        "github.event.pull_request.head.repo.full_name": FORK,
        "github.event.repository.default_branch": "main",
    }),
    ("dispatch-person", {
        "github.event_name": "workflow_dispatch",
        "github.ref": "refs/heads/main",
        "github.ref_name": "main",
        "github.repository": REPO,
        "github.actor": "alice",
        "github.triggering_actor": "alice",
        "github.event.repository.default_branch": "main",
    }),
    ("dispatch-bot", {
        "github.event_name": "workflow_dispatch",
        "github.ref": "refs/heads/main",
        "github.ref_name": "main",
        "github.repository": REPO,
        "github.actor": BOT,
        "github.triggering_actor": BOT,
        "github.event.repository.default_branch": "main",
    }),
    ("dispatch-bot-rerun-person", {
        "github.event_name": "workflow_dispatch",
        "github.ref": "refs/heads/main",
        "github.ref_name": "main",
        "github.repository": REPO,
        "github.actor": BOT,
        "github.triggering_actor": "alice",
        "github.event.repository.default_branch": "main",
    }),
    ("schedule", {
        "github.event_name": "schedule",
        "github.ref": "refs/heads/main",
        "github.ref_name": "main",
        "github.repository": REPO,
        "github.actor": BOT,
        "github.triggering_actor": BOT,
        "github.event.repository.default_branch": "main",
    }),
)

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


def load(name):
    r = subprocess.run(["yq", "-o=json", ".", os.path.join(WORKFLOWS_DIR, name)],
                       capture_output=True, text=True, check=True)
    return json.loads(r.stdout)


def load_yaml_optional(path):
    """Load a YAML file with yq, returning None if the file does not exist."""
    if not os.path.isfile(path):
        return None
    r = subprocess.run(["yq", "-o=json", ".", path],
                       capture_output=True, text=True, check=True)
    return json.loads(r.stdout)


def load_action():
    """Load the composite action .github/actions/rocq-lane/action.yml, or None if absent."""
    return load_yaml_optional(ACTION_PATH)


def load_local_action(uses, default_action):
    """Load a local composite action referenced as `./path` from ROOT."""
    if uses == COMPOSITE_USES or uses.startswith(COMPOSITE_USES + "@"):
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


# Reuse test_review.py's GitHub Actions expression evaluator rather than maintaining a second one.
def _load_evaluator():
    sys.dont_write_bytecode = True
    path = os.path.join(HERE, "test_review.py")
    spec = importlib.util.spec_from_file_location("_test_review_eval", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.evaluate, mod.interpolate


_EVAL_ERR = None
try:
    _RAW_EVALUATE, _RAW_INTERPOLATE = _load_evaluator()
except Exception as exc:  # pragma: no cover - surfaced as a clean FAIL in expression rows
    _RAW_EVALUATE = _RAW_INTERPOLATE = None
    _EVAL_ERR = f"could not import evaluator from .github/test_review.py: {exc}"


def _prepare_expr(expr, ctx):
    """Rewrite success() for test_review.evaluate (which handles cancelled/failure/always)."""
    val = "true" if ctx.get("success", True) else "false"
    return re.sub(r"\bsuccess\(\)", val, expr)


def evaluate(expression, ctx):
    if _RAW_EVALUATE is None:
        raise RuntimeError(_EVAL_ERR)
    return _RAW_EVALUATE(_prepare_expr(expression, ctx), ctx)


def interpolate(text, ctx):
    if _RAW_INTERPOLATE is None:
        raise RuntimeError(_EVAL_ERR)
    return re.sub(
        r"\$\{\{(.*?)\}\}",
        lambda m: "" if (v := evaluate(m.group(1), ctx)) is None else str(v),
        str(text),
    )


def truthy(v):
    return v not in (None, False, "", 0)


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
        for combo in itertools.product(*vals):
            rows.append(dict(zip(base_keys, combo)))
        for inc in includes:
            if isinstance(inc, dict):
                rows.append(dict(inc))
    else:
        for inc in includes:
            if isinstance(inc, dict):
                rows.append(dict(inc))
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


def make_scratch_repo():
    """Create a two-commit scratch git repo and return (tmpdir, head1_tree, head_tree)."""
    tmp = tempfile.mkdtemp(prefix="test-ci-git-")
    git_env = {
        "PATH": os.environ.get("PATH", ""),
        "HOME": tmp,
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": "/dev/null",
    }

    def git(*args):
        return subprocess.run(
            ["git", "-c", "user.name=t", "-c", "user.email=t@t", *args],
            cwd=tmp, env=git_env, capture_output=True, text=True, check=True,
        ).stdout.strip()

    git("init", "-q", "-b", "main")
    with open(os.path.join(tmp, "a.txt"), "w", encoding="utf-8") as f:
        f.write("commit 1\n")
    git("add", "a.txt")
    git("commit", "-q", "-m", "first")
    t1 = git("rev-parse", "HEAD^{tree}")
    with open(os.path.join(tmp, "b.txt"), "w", encoding="utf-8") as f:
        f.write("commit 2\n")
    git("add", "b.txt")
    git("commit", "-q", "-m", "second")
    t2 = git("rev-parse", "HEAD^{tree}")
    assert t1 != t2 and len(t1) == 40 and len(t2) == 40
    return tmp, t1, t2


def parse_github_output(text):
    """Parse GITHUB_OUTPUT lines (`key=value` and `key<<DELIM` heredocs)."""
    out = {}
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        if "<<" in line and ("=" not in line or line.index("<<") < line.index("=")):
            key, delim = line.split("<<", 1)
            i += 1
            buf = []
            while i < len(lines) and lines[i] != delim:
                buf.append(lines[i])
                i += 1
            out[key] = "\n".join(buf)
        elif "=" in line:
            key, val = line.split("=", 1)
            out[key] = val
        i += 1
    return out


def run_step_for_outputs(step, ctx, repo_dir, event_name):
    """Run a bash step in REPO_DIR with interpolated env and script; return its GITHUB_OUTPUT dict."""
    out_file = tempfile.NamedTemporaryFile(prefix="gh-out-", delete=False)
    out_file.close()
    try:
        env = {
            "PATH": os.environ.get("PATH", ""),
            "HOME": repo_dir,
            "RUNNER_OS": "Linux",
            "GITHUB_EVENT_NAME": event_name,
            "GITHUB_OUTPUT": out_file.name,
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": "/dev/null",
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
        with open(out_file.name, encoding="utf-8") as f:
            return parse_github_output(f.read())
    finally:
        if os.path.exists(out_file.name):
            os.unlink(out_file.name)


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
    for step in job.get("steps") or []:
        uses = str(step.get("uses") or "")
        if uses == COMPOSITE_USES or uses.startswith(COMPOSITE_USES + "@") or uses.startswith("./.github/actions/"):
            return True
    return False


def _job_has_save_step(job, action):
    for step in job.get("steps") or []:
        uses = str(step.get("uses") or "")
        if uses.startswith("actions/cache/save@") or re.match(r"^actions/cache@", uses):
            return True
        if uses.startswith("./"):
            local_act = load_local_action(uses, action)
            if local_act is None:
                return True
            for astep in (local_act.get("runs") or {}).get("steps") or []:
                auses = str(astep.get("uses") or "")
                if auses.startswith("actions/cache/save@") or re.match(r"^actions/cache@", auses):
                    return True
    return False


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


def evaluate_job_caches(job, action, event_ctx, repo_dir, run_all_keys=True):
    """Evaluate cache restore/save steps of JOB (and any composite it calls) for each matrix entry.

    Returns a list of dicts:
        {"matrix": entry, "restores": [...], "saves": [...]}
    where each restore/save dict holds id, scope ("job"|"composite"), active (bool),
    key, restore_keys (list[str]), path, prefix (from outputs if available), raw_with.
    """
    results = []
    event_name = event_ctx["github.event_name"]
    for entry in matrix_entries(job):
        ctx = dict(event_ctx)
        ctx["runner.os"] = "Linux"
        ctx["success"] = True
        ctx["cancelled"] = False
        ctx["failure"] = False
        for k, v in entry.items():
            ctx[f"matrix.{k}"] = v
        steps = job.get("steps") or []

        # Collect step ids whose outputs are referenced by cache steps in this job.
        needed_ids = set()
        for st in steps:
            if _cache_step_kind(str(st.get("uses") or "")):
                w = st.get("with") or {}
                needed_ids |= _referenced_step_ids(w.get("key"))
                needed_ids |= _referenced_step_ids(w.get("restore-keys"))
                needed_ids |= _referenced_step_ids(w.get("path"))
                needed_ids |= _referenced_step_ids(st.get("if"))

        restores = []
        saves = []
        for st in steps:
            if not eval_if(st.get("if"), ctx):
                continue
            sid = st.get("id")
            uses = str(st.get("uses") or "")
            if sid and (sid in needed_ids) and isinstance(st.get("run"), str) and run_all_keys:
                outs = run_step_for_outputs(st, ctx, repo_dir, event_name)
                for ok_k, ok_v in outs.items():
                    ctx[f"steps.{sid}.outputs.{ok_k}"] = ok_v
            kind = _cache_step_kind(uses)
            if kind:
                w = st.get("with") or {}
                key = str(eval_value(w.get("key") or "", ctx))
                rk_raw = str(eval_value(w.get("restore-keys") or "", ctx))
                rks = [line.strip() for line in rk_raw.splitlines() if line.strip()]
                path = str(eval_value(w.get("path") or "", ctx))
                rec = {
                    "id": sid, "scope": "job", "key": key, "restore_keys": rks,
                    "path": path, "raw_with": w,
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
                act_ctx = dict(event_ctx)
                act_ctx["runner.os"] = "Linux"
                act_ctx["success"] = True
                act_ctx["cancelled"] = False
                act_ctx["failure"] = False
                # Fill defaults from action.yml inputs, then override with caller's `with:`.
                for iname, idef in (local_act.get("inputs") or {}).items():
                    if isinstance(idef, dict) and "default" in idef:
                        act_ctx[f"inputs.{iname}"] = str(idef["default"])
                    else:
                        act_ctx[f"inputs.{iname}"] = ""
                for iname, ival in (st.get("with") or {}).items():
                    ev = eval_value(ival, ctx)
                    act_ctx[f"inputs.{iname}"] = "" if ev is None else str(ev)

                asteps = (local_act.get("runs") or {}).get("steps") or []
                aneeded = set()
                for ast in asteps:
                    if _cache_step_kind(str(ast.get("uses") or "")):
                        w = ast.get("with") or {}
                        aneeded |= _referenced_step_ids(w.get("key"))
                        aneeded |= _referenced_step_ids(w.get("restore-keys"))
                        aneeded |= _referenced_step_ids(w.get("path"))
                        aneeded |= _referenced_step_ids(ast.get("if"))
                key_outputs = {}
                for ast in asteps:
                    if not eval_if(ast.get("if"), act_ctx):
                        continue
                    asid = ast.get("id")
                    auses = str(ast.get("uses") or "")
                    if asid and (asid in aneeded or asid == "keys") and isinstance(ast.get("run"), str) and run_all_keys:
                        outs = run_step_for_outputs(ast, act_ctx, repo_dir, event_name)
                        for ok_k, ok_v in outs.items():
                            act_ctx[f"steps.{asid}.outputs.{ok_k}"] = ok_v
                        if asid == "keys":
                            key_outputs = outs
                    akind = _cache_step_kind(auses)
                    if akind:
                        w = ast.get("with") or {}
                        key = str(eval_value(w.get("key") or "", act_ctx))
                        rk_raw = str(eval_value(w.get("restore-keys") or "", act_ctx))
                        rks = [line.strip() for line in rk_raw.splitlines() if line.strip()]
                        path = str(eval_value(w.get("path") or "", act_ctx))
                        rec = {
                            "id": asid, "scope": "composite", "key": key,
                            "restore_keys": rks, "path": path, "raw_with": w,
                            "inputs_save": act_ctx.get("inputs.save", ""),
                            "key_outputs": dict(key_outputs),
                        }
                        if akind in ("restore", "both"):
                            restores.append(rec)
                        if akind in ("save", "both"):
                            saves.append(rec)
                        if asid:
                            act_ctx[f"steps.{asid}.outputs.cache-hit"] = "false"
        results.append({"matrix": entry, "restores": restores, "saves": saves})
    return results


def parse_sexps(text):
    """Parse dune s-expressions: atoms, quoted strings with escapes, and `;` line comments."""
    n = len(text)
    i = 0

    def skip():
        nonlocal i
        while i < n:
            c = text[i]
            if c in " \t\r\n":
                i += 1
            elif c == ";":
                while i < n and text[i] != "\n":
                    i += 1
            else:
                break

    def read_one():
        nonlocal i
        skip()
        if i >= n:
            return None
        c = text[i]
        if c == "(":
            i += 1
            items = []
            while True:
                skip()
                if i >= n:
                    raise ValueError("unclosed '(' in s-expression")
                if text[i] == ")":
                    i += 1
                    return items
                items.append(read_one())
        if c == ")":
            raise ValueError(f"unexpected ')' at offset {i}")
        if c == '"':
            i += 1
            buf = []
            while i < n:
                ch = text[i]
                if ch == "\\":
                    i += 1
                    if i >= n:
                        raise ValueError("unterminated escape in string")
                    esc = text[i]
                    buf.append({"n": "\n", "t": "\t", "r": "\r", '"': '"', "\\": "\\"}.get(esc, esc))
                    i += 1
                elif ch == '"':
                    i += 1
                    return "".join(buf)
                else:
                    buf.append(ch)
                    i += 1
            raise ValueError("unterminated string in s-expression")
        start = i
        while i < n and text[i] not in " \t\r\n();\"":
            i += 1
        return text[start:i]

    forms = []
    while True:
        skip()
        if i >= n:
            break
        forms.append(read_one())
    return forms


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
    new_wfs_present = all(w in workflows for w in ("dune-cache.yml", "rocq-dev.yml", "opam-install.yml"))
    if new_wfs_present:
        expected_desc = (
            "ci.yml:build, dune-cache.yml:<job>, rocq-dev.yml:<job>, "
            "opam-install.yml:<job> (no dune cache)"
        )
    else:
        expected_desc = "ci.yml:build, ci.yml:opam (main before T2-T5)"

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
            ev_ctx = C1_EVENTS[2][1]  # pull_request fallback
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
    if new_wfs_present:
        expected_wfs = {"ci.yml", "dune-cache.yml", "rocq-dev.yml", "opam-install.yml"}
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
    dune_cache_jobs = []
    if "dune-cache.yml" in workflows:
        dune_cache_jobs = [
            jid for jid, job in (workflows["dune-cache.yml"].get("jobs") or {}).items()
            if isinstance(job, dict) and (_job_uses_composite(job) or _job_has_save_step(job, action))
        ]
    rocq_dev_jobs = []
    if "rocq-dev.yml" in workflows:
        rocq_dev_jobs = [
            jid for jid, job in (workflows["rocq-dev.yml"].get("jobs") or {}).items()
            if isinstance(job, dict) and (_job_uses_composite(job) or _job_has_save_step(job, action))
        ]

    expected = {
        ("ci.yml", "build"): {"pr-repo": "-pr-"},
    }
    for jid in (dune_cache_jobs or ["<missing>"]):
        expected[("dune-cache.yml", jid)] = {
            "schedule": "-main-",
            "dispatch-bot": "-main-",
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
            if _job_uses_composite(job) or _job_has_save_step(job, action):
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
                    ok = bool(saved_records) and all(
                        p.startswith("dune-") and p.endswith(want_kind) and path == want_path
                        for _, p, path in saved_records
                    )
                    got_desc = [(p, path) for _, p, path in saved_records] if saved_records else "none"
                    report(
                        ok,
                        f"C1     {fname}:{jid} on {ev_label:26} saves {got_desc} (wanted *{want_kind} at {want_path})",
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
    """C2: composite action keys, prefixes, paths, matrix equality, and fetch-depth: 2."""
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

    # Gather (rocq, dune) pairs from ci.yml `build` and dune-cache.yml.
    ci_wf = workflows.get("ci.yml")
    dc_wf = workflows.get("dune-cache.yml")
    ci_build = ((ci_wf or {}).get("jobs") or {}).get("build")
    ci_pairs = matrix_rocq_dune(ci_build) if ci_build else []
    dc_jobs = [
        job for job in ((dc_wf or {}).get("jobs") or {}).values()
        if isinstance(job, dict) and (_job_uses_composite(job) or _job_has_save_step(job, action))
    ]
    dc_pairs = matrix_rocq_dune(dc_jobs[0]) if dc_jobs else []

    test_pairs = list(dict.fromkeys(ci_pairs + dc_pairs)) or [("9.2", "3.23.1"), ("9.3", "3.24.2")]

    # 2. Run `keys` step for each (rocq, dune), event in (pull_request, workflow_dispatch, schedule), save in (base, pr, none).
    for rocq, dune in test_pairs:
        for ev_name, want_restore_tree in (("pull_request", t1), ("workflow_dispatch", t2), ("schedule", t2)):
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
                    outs = run_step_for_outputs(keys_step, ctx, repo_dir, ev_name)
                    for k, v in outs.items():
                        ctx[f"steps.keys.outputs.{k}"] = v
                    bp = outs.get("base-prefix", "")
                    pp = outs.get("pr-prefix", "")
                    lp = outs.get("legacy-prefix", "")
                    rk = outs.get("restore-key", "")
                    pk = outs.get("pr-key", "")
                    sk = outs.get("save-key", "")
                    sp = outs.get("save-prefix", "")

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
                    prefixes = (bp, pp, lp)
                    if not all(p.startswith("dune-") for p in prefixes):
                        problems.append(f"prefixes must start with dune-: {prefixes}")
                    if not (rocq in bp and dune in bp and rocq in pp and dune in pp and rocq in lp and dune in lp):
                        problems.append(f"prefixes must name rocq={rocq} and dune={dune}: {prefixes}")
                    for a, b in itertools.permutations(prefixes, 2):
                        if a and b and a.startswith(b):
                            problems.append(f"prefix overlap: {b!r} prefixes {a!r}")
                    if rk != bp + want_restore_tree:
                        problems.append(f"restore-key {rk!r} != {bp + want_restore_tree!r}")
                    if rb_key != rk:
                        problems.append(f"restore-base key {rb_key!r} != restore-key {rk!r}")
                    if rb_rks != [bp, lp]:
                        problems.append(f"restore-base restore-keys {rb_rks!r} != {[bp, lp]!r}")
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
                        if sp != bp or sk != bp + t2 or sv_key != sk:
                            problems.append(f"save=base key/prefix mismatch: sp={sp!r}, sk={sk!r}, sv_key={sv_key!r}")
                        if sv_path != rb_path:
                            problems.append(f"save=base path {sv_path!r} != restore-base path {rb_path!r}")
                    elif save_mode == "pr":
                        if not sv_runs:
                            problems.append("save step did not run for save=pr")
                        if sp != pp or sk != pp + t2 or sv_key != sk:
                            problems.append(f"save=pr key/prefix mismatch: sp={sp!r}, sk={sk!r}, sv_key={sv_key!r}")
                        if sv_path != rp_path:
                            problems.append(f"save=pr path {sv_path!r} != restore-pr path {rp_path!r}")
                    else:
                        if sv_runs:
                            problems.append("save step ran for save=none")
                        if sp != "" or sk != "":
                            problems.append(f"save=none outputs not empty: sp={sp!r}, sk={sk!r}")
                    report(
                        not problems,
                        f"C2     keys rocq={rocq} dune={dune} ev={ev_name:12} save={save_mode:4}"
                        + ("" if not problems else f" FAIL: {problems}"),
                    )
                except Exception as exc:
                    report(False, f"C2     keys rocq={rocq} dune={dune} ev={ev_name:12} save={save_mode:4} error: {exc}")

    # 3. Matrix equality between ci.yml `build` and dune-cache.yml, and identical base prefixes
    #    evaluated end-to-end through both workflows' actual composite calls.
    want_pairs = [("9.2", "3.23.1"), ("9.3", "3.24.2")]
    report(
        bool(ci_pairs) and bool(dc_pairs) and sorted(ci_pairs) == sorted(dc_pairs) == want_pairs,
        f"C2     matrices equal: ci.yml build={ci_pairs}, dune-cache.yml={dc_pairs} (wanted {want_pairs})",
    )

    if ci_build and dc_jobs:
        try:
            pr_ctx = dict(C1_EVENTS)["pr-repo"]
            sched_ctx = dict(C1_EVENTS)["schedule"]
            ci_lanes = evaluate_job_caches(ci_build, action, pr_ctx, repo_dir)
            dc_lanes = evaluate_job_caches(dc_jobs[0], action, sched_ctx, repo_dir)
            ci_base = {}
            for lane in ci_lanes:
                pair = (str(lane["matrix"].get("rocq", "")), str(lane["matrix"].get("dune", "")))
                rb = next((r for r in lane["restores"] if r["id"] == "restore-base"), None)
                ci_base[pair] = rb["restore_keys"][0] if (rb and rb["restore_keys"]) else None
            dc_base = {}
            for lane in dc_lanes:
                pair = (str(lane["matrix"].get("rocq", "")), str(lane["matrix"].get("dune", "")))
                sv = lane["saves"][0] if lane["saves"] else None
                dc_base[pair] = sv["key"][:-len(t2)] if (sv and sv["key"].endswith(t2)) else (sv["key"] if sv else None)
            for pair in sorted(set(ci_base) | set(dc_base)):
                cb = ci_base.get(pair)
                db = dc_base.get(pair)
                report(
                    bool(cb) and cb == db,
                    f"C2     base prefix {pair}: ci.yml restore-base={cb!r}, dune-cache.yml save={db!r}",
                )
        except Exception as exc:
            report(False, f"C2     base prefix comparison error: {exc}")
    else:
        report(False, f"C2     base prefix comparison: missing ci.yml:build ({ci_build is not None}) or dune-cache.yml job ({bool(dc_jobs)})")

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

    # Trigger checks for rocq-dev.yml, opam-install.yml, and dune-cache.yml.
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

    dc = workflows.get("dune-cache.yml")
    if dc is None:
        report(False, "C3     dune-cache.yml is missing")
    else:
        on = normalize_on(dc)
        sched = on.get("schedule")
        wd = on.get("workflow_dispatch")
        ok = (
            set(on) == {"workflow_dispatch", "schedule"}
            and not (isinstance(wd, dict) and wd.get("inputs"))
            and isinstance(sched, list)
            and len(sched) == 1
            and isinstance(sched[0], dict)
            and bool(sched[0].get("cron"))
        )
        report(ok, f"C3     dune-cache.yml on: is workflow_dispatch (no inputs) and one schedule (got {on!r})")

    # No workflow's `needs` or `workflow_run.workflows` names any of the three.
    isolated_files = ("rocq-dev.yml", "opam-install.yml", "dune-cache.yml")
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
    report(not bad_refs, f"C3     no workflow needs or workflow_run names the three (found: {bad_refs})")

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
        w = st.get("with") or {}
        sparse = str(w.get("sparse-checkout") or "").strip()
        sparse_lines = [line.strip() for line in sparse.splitlines() if line.strip()]
        only_prune_script = sparse_lines == [".github/cache-prune.sh"]
        ref_expr = w.get("ref")
        if has_pr:
            if ref_expr is None:
                return False, "checkout on pull_request workflow has no ref (checks out PR)"
            ref_on_pr = str(eval_value(ref_expr, pr_ctx))
            if ref_on_pr != "main":
                return False, f"checkout ref on pull_request evaluates to {ref_on_pr!r} (wanted 'main')"
        else:
            # Non-PR workflow (schedule / workflow_dispatch): checks out default branch or sparse prune script.
            if ref_expr is not None:
                sched_ctx = dict(C1_EVENTS)["schedule"]
                sched_ctx["github.sha"] = "a" * 40
                ref_val = str(eval_value(ref_expr, sched_ctx))
                if ref_val not in ("main", "a" * 40, "refs/heads/main"):
                    return False, f"unexpected checkout ref {ref_val!r}"
        _ = only_prune_script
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
    """C4: every prune job holds actions: write, checks out no PR file, and passes exact prefixes."""
    tree = "1234567890abcdef" * 2 + "12345678"
    other_tree = "fedcba0987654321" * 2 + "87654321"
    four_prefixes = [
        "dune-v2-build-Linux-rocq9.2-dune3.23.1-main-",
        "dune-v2-build-Linux-rocq9.2-dune3.23.1-pr-",
        "dune-v2-push-rocq9.2-dune3.23.1-",
        "dune-build-Linux-rocq9.2-dune3.23.1-",
    ]
    ci_fixture = [p + tree for p in four_prefixes] + [four_prefixes[0] + other_tree]

    targets = ["ci.yml", "dune-cache.yml", "rocq-dev.yml"]
    for fname in targets:
        wf = workflows.get(fname)
        if wf is None:
            # On today's main, dune-cache.yml and rocq-dev.yml do not exist yet:
            # C4 reports ci.yml ok and reports missing files only when they exist or as separate rows.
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
                want_prefixes = sorted(four_prefixes)
            else:
                lane_pairs = []
                for oj in (wf.get("jobs") or {}).values():
                    if isinstance(oj, dict) and _job_uses_composite(oj):
                        lane_pairs.extend(matrix_rocq_dune(oj))
                lane_main = [
                    f"dune-v2-build-Linux-rocq{r}-dune{d}-main-"
                    for r, d in dict.fromkeys(lane_pairs)
                ]
                all_prefixes = list(dict.fromkeys(four_prefixes + lane_main))
                fixture = [p + tree for p in all_prefixes] + [all_prefixes[0] + other_tree]
                want_prefixes = sorted(lane_main)

            try:
                calls = []
                for st in prune_steps:
                    calls.extend(_run_prune_step(st["run"], fixture, tree))
                got_prefixes = sorted(p for p, _ in calls)
                args_ok = all(k == p + tree for p, k in calls)
                # For dune-cache.yml / rocq-dev.yml, every pruned prefix must be a `-main-` prefix
                # covering all of this workflow's lanes (and no `-pr-`, `-push-`, or legacy prefix).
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


def check_c6(report):
    """C6: tests/extraction/dune runs tools/extraction_smoke.sh for both smoke targets."""
    if not os.path.isfile(EXTRACTION_DUNE):
        report(False, f"C6     missing {EXTRACTION_DUNE}")
        return
    try:
        with open(EXTRACTION_DUNE, encoding="utf-8") as f:
            forms = parse_sexps(f.read())
    except Exception as exc:
        report(False, f"C6     failed to parse tests/extraction/dune: {exc}")
        return

    rules_by_target = {}
    for form in forms:
        if isinstance(form, list) and form and form[0] == "rule":
            fields = {}
            for item in form[1:]:
                if isinstance(item, list) and item and isinstance(item[0], str):
                    fields[item[0]] = item[1:]
            t = fields.get("target")
            if t and len(t) == 1 and isinstance(t[0], str):
                rules_by_target[t[0]] = fields

    def find_runs(expr):
        out = []
        if isinstance(expr, list) and expr:
            if expr[0] == "run":
                out.append(expr[1:])
            else:
                for sub in expr:
                    out.extend(find_runs(sub))
        return out

    specs = (
        (
            "checked_input_smoke.passed",
            "input",
            "%{project_root}/theories/LinuxProcessSem/Checks/Extraction.v",
            "checked_input_smoke.ml",
        ),
        (
            "checked_isa_smoke.passed",
            "isa",
            "%{project_root}/theories/Riscv/Extraction.v",
            "checked_isa_smoke.ml",
        ),
    )
    want_glob = ["glob_files_rec", "%{project_root}/theories/*.vo"]
    want_script = "%{project_root}/tools/extraction_smoke.sh"

    for target, check_name, extraction_v, ml_file in specs:
        fields = rules_by_target.get(target)
        if fields is None:
            report(False, f"C6     tests/extraction/dune has no rule with target {target}")
            continue
        runs = find_runs(fields.get("action") or [])
        want_argv = [
            "bash",
            want_script,
            "--theories",
            "%{project_root}/theories",
            check_name,
        ]
        action_ok = any(r == want_argv for r in runs)
        deps = fields.get("deps") or []
        missing_deps = []
        for req in (want_glob, want_script, extraction_v, ml_file):
            if req not in deps:
                missing_deps.append(req)
        report(
            action_ok and not missing_deps,
            f"C6     tests/extraction/dune {target}: runs={runs!r}, missing_deps={missing_deps!r}",
        )


#: workflow file -> (the workflow, its gate job, the jobs its gate does not need)
WORKFLOWS = {
    # `prune` and `cache` run outside the gate: prune deletes old caches, cache dispatches dune-cache.yml.
    "ci.yml": (load("ci.yml"), "ci", {"prune", "cache"}),
    "review-tests.yml": (load("review-tests.yml"), "gate", set()),
}


def main():
    failures = 0

    def report(ok, line):
        nonlocal failures
        failures += not ok
        print(("ok   " if ok else "FAIL ") + line)

    # Gate checks: ci.yml (static + G1 + G3) and review-tests.yml (generic gate cases).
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

        if name == "ci.yml":
            want_env = {"NEEDS": "${{ toJSON(needs) }}", "EVENT": "${{ github.event_name }}"}
            report(
                set(need_list) == want and job.get("if") == "always()"
                and step.get("env") == want_env,
                f"gate   {jname:14} needs {sorted(need_list)} (wanted {sorted(want)}), if {job.get('if')},"
                f" env {step.get('env')}",
            )

            def judge_ci(results, event):
                needs = {j: {"result": r, "outputs": {}} for j, r in results.items()}
                return subprocess.run(
                    ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", step["run"]],
                    env=dict(os.environ, NEEDS=json.dumps(needs), EVENT=event),
                    capture_output=True, text=True,
                ).returncode

            jobs = sorted(need_list)
            pr_pass = {j: ("success" if j in ("checks", "build") else "skipped") for j in jobs}
            rc = judge_ci(pr_pass, "pull_request")
            report(
                rc == 0,
                f"G1     {jname:14} pull_request checks+build succeeded{'':10} exit {rc}, wanted 0",
            )
            for other in jobs:
                for result in ("failure", "cancelled", "skipped"):
                    if other not in ("checks", "build") and result == "skipped":
                        continue
                    case = dict(pr_pass)
                    case[other] = result
                    rc = judge_ci(case, "pull_request")
                    report(
                        rc != 0,
                        f"G3     {jname:14} pull_request {other + ' ' + result:31} exit {rc}, wanted non-zero",
                    )
            for ev in ("push", "workflow_dispatch", "schedule"):
                rc = judge_ci(dict.fromkeys(jobs, "success"), ev)
                report(
                    rc != 0,
                    f"G3     {jname:14} {ev + ' all succeeded':44} exit {rc}, wanted non-zero",
                )
                if "build" in jobs:
                    case = {j: ("skipped" if j == "build" else "success") for j in jobs}
                    rc = judge_ci(case, ev)
                    report(
                        rc != 0,
                        f"G3     {jname:14} {ev + ' build skipped':44} exit {rc}, wanted non-zero",
                    )
        else:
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
            report(rc == 0, f"{jname:14} every job succeeded{'':24} exit {rc}, wanted 0")
            for other in jobs:
                for result in ("failure", "cancelled", "skipped"):
                    rc = judge({j: result if j == other else "success" for j in jobs})
                    report(rc != 0, f"{jname:14} {other + ' ' + result:43} exit {rc}, wanted non-zero")
    # The step of the job of test_review.py, run from the root of the checkout, as GitHub runs it, with SAMPLE in the
    # place of test_review.py, once in each shard of the job's matrix with the env of the step for that shard.
    review = WORKFLOWS["review-tests.yml"][0]["jobs"]["review-workflow-review"]
    step = review["steps"][-1]
    run = step["run"]
    report(run.count(".github/test_review.py") == 1, f"runner the step names .github/test_review.py once: {run!r}")
    shards = review["strategy"]["matrix"]["shard"]
    envs = [{k: str(v).replace("${{ matrix.shard }}", str(s)) for k, v in (step.get("env") or {}).items()}
            for s in shards]
    with tempfile.TemporaryDirectory(prefix="test-ci-") as folder:
        sample = os.path.join(folder, "test_sample.py")
        with open(sample, "w", encoding="utf-8") as f:
            f.write(SAMPLE)
        script = run.replace(".github/test_review.py", shlex.quote(sample))
        for failing in ("", "a,d", "d", "a,b,c,d"):
            want = sorted(failing.split(",")) if failing else []
            listed, ran, codes = [], 0, []
            for env in envs:
                r = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", script],
                                   cwd=os.path.dirname(HERE), env=dict(os.environ, FAILING=failing, **env),
                                   capture_output=True, text=True)
                out = r.stdout + r.stderr
                # The list after the output of the processes: each line ends with the process that ran the test.
                mine = sorted(re.findall(r"^FAIL: test_([a-d]) .*\[process [0-9]+\]$", out, re.M))
                listed += mine
                codes.append(r.returncode)
                # Each process ends with "Ran <n> tests": together they ran every test of the shard, the ones after a
                # failure too.
                ran += sum(int(n) for n in re.findall(r"^Ran ([0-9]+) tests? in ", out, re.M))
                report((r.returncode == 0) == (not mine),
                       f"runner {'failing ' + (failing or 'none'):30} shard {env or 'none'} exit {r.returncode},"
                       f" listed {mine}")
            # The shards together run each test once, and list each test that failed once.
            report(sorted(listed) == want and ran == 4 and all(c == 0 for c in codes) == (not want),
                   f"runner {'failing ' + (failing or 'none'):30} {len(envs)} shards listed {sorted(listed)} (wanted"
                   f" {want}), ran {ran} of the 4 tests")

    # Rows C0, C1, C2, C3, C4, C6.
    workflows = load_all_workflows()
    action = load_action()
    repo_dir, t1, t2 = make_scratch_repo()
    try:
        for label, fn in (
            ("C0", lambda: check_c0(report, workflows, action, repo_dir, (t1, t2))),
            ("C1", lambda: check_c1(report, workflows, action, repo_dir, (t1, t2))),
            ("C2", lambda: check_c2(report, workflows, action, repo_dir, t1, t2)),
            ("C3", lambda: check_c3(report, workflows)),
            ("C4", lambda: check_c4(report, workflows)),
            ("C6", lambda: check_c6(report)),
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
