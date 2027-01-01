#!/usr/bin/env bash
# Run one configuration using the unmodified Comparator and lean4export.
set -euo pipefail
cd "$(dirname "$0")/.."
config="${1:?pass one Comparator JSON file}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
ulimit -S -s "$(ulimit -H -s)"
export COMPARATOR_LEAN4EXPORT="$PWD/tools/lean4export/.lake/build/bin/lean4export"
if [[ -z "${COMPARATOR_LANDRUN:-}" ]] && ! command -v landrun >/dev/null; then
  if [[ "$(uname -s)" == Darwin || "${QFT_TRUST_LOCAL:-0}" == 1 ]]; then
    echo "Local runner: no Landrun process isolation. Use trusted sources only." >&2
    export COMPARATOR_LANDRUN="$PWD/tools/comparator/scripts/fake-landrun.sh"
  else
    echo "Install Landrun or explicitly set QFT_TRUST_LOCAL=1 for trusted code." >&2
    exit 2
  fi
fi
exec lake env "$PWD/tools/comparator/.lake/build/bin/comparator" "$config"
