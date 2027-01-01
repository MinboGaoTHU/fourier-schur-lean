#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export LAKE_JOBS="${LAKE_JOBS:-1}"

usage() {
  cat <<'HELP'
Usage: bash reproduce.sh [mode]
  integrity     Check the release offline with Python 3.9+ (default)
  sample        Compare and replay 1,470 targets including Lemma 8.3
  quick         Build QFT and check the axioms of Theorem 1.1
  paper         Run standalone Comparator on QFT and QFTChallenge
  axioms        Recompute and compare the 45,614 individual axiom reports
  replay        Run Comparator as a library and replay the solution modules
  closed        Replay the full base dependency closure from an empty kernel
  cli [1..11]   Run one or all standalone base Comparator batches
  obstruction   Compare the strict SU gate-library obstruction separately
  all           Run integrity, quick, paper, axioms, replay, closed and cli
Logs go to .lake/qft/. See docs/verification.md for the trust model.
HELP
}

mode="${1:-integrity}"
case "$mode" in
  -h|--help|help) usage; exit 0 ;;
  sample|quick|paper|integrity|axioms|replay|closed|cli|obstruction|all) ;;
  *) usage >&2; exit 2 ;;
esac
if (( $# > 1 )) && [[ "$mode" != cli || $# != 2 || ! "$2" =~ ^([1-9]|10|11)$ ]]; then
  usage >&2
  exit 2
fi
if [[ "$mode" == integrity || "$mode" == all ]]; then
  python3 verification/verify.py
  if [[ "$mode" == integrity ]]; then exit 0; fi
fi

ulimit -S -s "$(ulimit -H -s)"
mkdir -p .lake/qft
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
  lake exe cache get
fi

run_logged() {
  local label="$1" log=".lake/qft/$1.log"
  shift
  echo "Running $label  ($log)"
  if "$@" >"$log" 2>&1; then
    tail -n 1 "$log" | cut -c 1-180
  else
    tail -n 25 "$log" | cut -c 1-300 >&2
    return 1
  fi
}
tools_ready=0
build_tools() {
  if (( tools_ready == 0 )); then
    (cd tools/comparator && lake build comparator lean4export)
    tools_ready=1
  fi
}
solution_ready=0
build_solution() {
  if (( solution_ready == 0 )); then
    run_logged solution lake build +Solution:olean
    solution_ready=1
  fi
}
compare() {
  build_tools
  run_logged "$1" bash verification/cli.sh "$2"
  grep -q 'Lean default kernel accepts the solution' ".lake/qft/$1.log"
  grep -q 'Your solution is okay!' ".lake/qft/$1.log"
}
batch() {
  local config
  config="$(python3 verification/verify.py batch "$1")"
  compare "batch-$1" "$config"
}
if [[ "$mode" == quick || "$mode" == all ]]; then
  run_logged qft lake build +QFT:olean
  lake env lean -j1 verification/Quick.lean | tee .lake/qft/quick.log
fi
if [[ "$mode" == paper || "$mode" == all ]]; then
  compare paper verification/paper.json
fi
if [[ "$mode" == axioms || "$mode" == all ]]; then
  build_solution
  lake env lean -j1 verification/PerTarget.lean | tee .lake/qft/axioms.log
  python3 verification/verify.py axioms
fi
if [[ "$mode" == replay || "$mode" == sample || "$mode" == all ]]; then
  build_tools
  if [[ "$mode" == sample ]]; then
    roots=()
    for topic in Foundations.CircuitModel Foundations.MatrixMultiplication \
                 MatrixMultiplication.RationalRank Fourier.CosetCircuits HarmonicAnalysis.HermiteState; do
      roots+=("+FourierSchur.$topic:olean" "+Reference.$topic:olean")
    done
    run_logged sample-build lake build "${roots[@]}"
  else
    build_solution
    run_logged challenge lake build +Challenge:olean
  fi
  extra="$PWD/tools/comparator/.lake/build/lib/lean:$PWD/tools/lean4export/.lake/build/lib/lean"
  library_path="$(lake env printenv LEAN_PATH):$extra"
  if [[ "$mode" == sample ]]; then
    LEAN_PATH="$library_path" lean -j1 --run verification/Replay.lean sample | tee .lake/qft/sample.log
  else
    LEAN_PATH="$library_path" lean -j1 --run verification/Replay.lean | tee .lake/qft/replay.log
  fi
fi
if [[ "$mode" == closed || "$mode" == all ]]; then
  build_solution
  lake env lean -j1 --run verification/ClosedKernel.lean | tee .lake/qft/closed.log
fi
if [[ "$mode" == cli || "$mode" == all ]]; then
  if [[ -n "${2:-}" ]]; then
    batch "$2"
  else
    for i in {1..11}; do batch "$i"; done
  fi
fi
if [[ "$mode" == obstruction ]]; then
  compare obstruction verification/obstructions.json
fi
