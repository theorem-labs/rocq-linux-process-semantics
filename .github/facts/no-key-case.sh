#!/usr/bin/env bash
# The case of a `post` with no key, on the test branch legion/OSSV-1268.facts
# (OSSV-1268 R8, check k4; "What a branch can show" in dispatch://OSSV-1268/spec).
#
#   bash .github/facts/no-key-case.sh          # post holds no key: the case
#   bash .github/facts/no-key-case.sh true     # the control: post holds a key
#
# It reads the two steps of the compiled job `verdict` from
# .github/workflows/review.lock.yml with yq, and runs each `run:` body under
# `bash --noprofile --norc -eo pipefail`, with the value of the step's env
# `${{ secrets.OSS_VERIFY_APP_PRIVATE_KEY != '' }}` set to the argument (default
# `false`) and the stand-in .github/facts/gh first on PATH. It prints each call
# that the stand-in recorded and each step's exit code. It passes when the
# stand-in recorded no call that writes and both steps exit 0. With `true`, the
# second step writes the check run, so the control fails.
set -u
has_key=${1:-false}
here=$(cd "$(dirname "$0")" && pwd)
lock="$here/../workflows/review.lock.yml"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/bin"
cp "$here/gh" "$work/bin/gh"
chmod +x "$work/bin/gh"
export GH_STANDIN_LOG="$work/calls"
: > "$GH_STANDIN_LOG"

key_step="Whether post holds the key"
record_step="Record the check run"
field() { yq ".jobs.verdict.steps[] | select(.name == \"$1\") | $2" "$lock"; }

fail=0
expect_env() {
  local got
  got=$(field "$1" ".env.$2")
  if [ "$got" != "$3" ]; then
    echo "FAIL: step '$1' sets $2 to '$got', not '$3'"
    fail=1
  fi
}
expect_env "$key_step" HAS_KEY "\${{ secrets.OSS_VERIFY_APP_PRIVATE_KEY != '' }}"
expect_env "$record_step" PRESENT "\${{ steps.key.outputs.present }}"
[ "$(field "$key_step" '.id')" = key ] || { echo "FAIL: step '$key_step' has no id key"; fail=1; }
[ "$(field "$record_step" '.if')" = null ] || { echo "FAIL: step '$record_step' has an if:, which this script does not evaluate"; fail=1; }

run_step() {
  local name=$1
  shift
  env -i HOME="$work" PATH="$work/bin:$PATH" GH_STANDIN_LOG="$GH_STANDIN_LOG" \
    GITHUB_REPOSITORY=theorem-labs/rocq-linux-process-semantics \
    GITHUB_OUTPUT="$work/output" GITHUB_STEP_SUMMARY="$work/summary" "$@" \
    bash --noprofile --norc -eo pipefail -c "$(field "$name" .run)"
}

: > "$work/output"
run_step "$key_step" HAS_KEY="$has_key"
rc1=$?
present=$(sed -n 's/^present=//p' "$work/output")
echo "step '$key_step' (HAS_KEY=$has_key): exit $rc1, output present=$present"

run_step "$record_step" PRESENT="$present" HEAD=0123456789abcdef0123456789abcdef01234567
rc2=$?
echo "step '$record_step': exit $rc2"

echo "calls the stand-in gh recorded: $(wc -l < "$GH_STANDIN_LOG")"
sed 's/^/  /' "$GH_STANDIN_LOG"
writes=$(grep -c ' writes$' "$GH_STANDIN_LOG")
if [ "$fail" = 0 ] && [ "$rc1" = 0 ] && [ "$rc2" = 0 ] && [ "$writes" = 0 ]; then
  echo "PASS: no call writes and both steps exit 0"
  exit 0
fi
echo "FAIL: $writes call(s) write; step exits $rc1 and $rc2"
exit 1
