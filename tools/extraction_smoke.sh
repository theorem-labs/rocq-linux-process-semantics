#!/usr/bin/env bash
# Runs the extraction checks: compiles an Extraction.v of the theory, which
# writes an OCaml model as a side effect, builds a test of tests/extraction
# against that GENERATED code, and runs it. A change that breaks extraction,
# or fails a check on the extracted code, makes the script exit non-zero and
# name the check.
#
#   tools/extraction_smoke.sh [--theories DIR] [--work DIR] [input|isa ...]
#
#   input  theories/LinuxProcessSem/Checks/Extraction.v writes syscall_model.ml
#          and .mli; tests/extraction/checked_input_smoke.ml checks them.
#   isa    theories/Riscv/Extraction.v writes riscv_model.ml and .mli;
#          tests/extraction/checked_isa_smoke.ml checks them.
#
# With no check named it runs input, then isa. DIR of --theories holds the
# theory's built .vo files (default: _build/default/theories of this
# repository). Each check works in its own subdirectory of --work (default: a
# new temporary directory that the script removes on exit; a directory given
# here stays). The script finds its sources from its own location, so it runs
# from any directory.
#
# One text runs these checks on both paths: each of the two rules of
# tests/extraction/dune runs this script for its check, so a pull request's
# dune build runs it, and the push job of ci.yml, which builds nothing with
# dune, runs it too. So the two paths cannot check different things.
#
# Each check copies its Extraction.v into its own directory and compiles it
# there, because rocq writes the extracted .ml and .mli into its working
# directory and ocamlopt writes its objects beside its sources: so nothing
# lands beside the theory's sources, or in the directory where dune runs the
# rule as a file that the rule does not declare. The name of the copy decides
# nothing: the [Extraction] command inside the file names its own output.
#
# The extracted code is generated, so its warnings are not ours to fix:
# `-w -a` turns every warning off.
set -euo pipefail

prog=tools/extraction_smoke.sh
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)

usage() {
  echo "usage: $prog [--theories DIR] [--work DIR] [input|isa ...]"
}

usage_error() {
  echo "$prog: $1" >&2
  usage >&2
  exit 2
}

theories=$root/_build/default/theories
work=
checks=()
while (($#)); do
  case $1 in
    --theories | --work)
      (($# >= 2)) || usage_error "$1 needs a directory"
      if [[ $1 == --theories ]]; then theories=$2; else work=$2; fi
      shift 2
      ;;
    -h | --help)
      usage
      exit 0
      ;;
    input | isa)
      checks+=("$1")
      shift
      ;;
    *)
      usage_error "unknown check or option: $1"
      ;;
  esac
done
((${#checks[@]})) || checks=(input isa)

# The checks cd into their own directories, so each directory given becomes
# an absolute path before that: --theories here, --work below.
[[ -d $theories ]] || usage_error "no directory $theories: build the theory first"
theories=$(cd "$theories" && pwd)

# The check that runs now, so that the exit trap can name it on a failure.
current=
scratch=
on_exit() {
  local status=$?
  if ((status != 0)) && [[ -n $current ]]; then
    echo "$prog: the $current check failed (exit status $status)" >&2
  fi
  if [[ -n $scratch ]]; then
    rm -rf -- "$scratch"
  fi
  exit "$status"
}
trap on_exit EXIT

if [[ -z $work ]]; then
  scratch=$(mktemp -d)
  work=$scratch
fi
mkdir -p "$work"
work=$(cd "$work" && pwd)

# Prints a command, then runs it; set -e ends the script when it fails.
run() {
  echo "[$current] + $*"
  "$@"
}

# smoke SOURCE COPY MODEL PACKAGES TEST: the check named by $current.
smoke() {
  local source=$1 copy=$2 model=$3 packages=$4 test=$5
  local dir=$work/$current
  mkdir -p "$dir"
  cd "$dir"
  echo "[$current] in $dir"
  run cp "$root/$source" "$copy"
  run cp "$root/tests/extraction/$test.ml" "$test.ml"
  # A plain `rocq c` (no -boot) finds Stdlib, stdpp, ReadFile and Flocq on
  # the installed load path, as a user of the published package would; -R
  # maps the built theory to its logical name.
  run rocq c -R "$theories" LinuxProcessSemantics "$copy"
  run ocamlfind ocamlopt -package "$packages" -linkpkg -w -a \
    "$model.mli" "$model.ml" "$test.ml" -o "$test"
  # The test prints one line per check and exits 1 when a check fails.
  run "./$test"
  echo "[$current] passed"
}

for current in "${checks[@]}"; do
  case $current in
    input)
      # rocq-runtime.kernel is where extraction's realisation of a primitive
      # string lives (module Pstring): the model's measured vDSO images are
      # PrimString literals, and the checker reaches them.
      smoke theories/LinuxProcessSem/Checks/Extraction.v Extraction.v \
        syscall_model zarith,rocq-runtime.kernel checked_input_smoke
      ;;
    isa)
      smoke theories/Riscv/Extraction.v RiscvExtraction.v \
        riscv_model zarith checked_isa_smoke
      ;;
  esac
done
current=
