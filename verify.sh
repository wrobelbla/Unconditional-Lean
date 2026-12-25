#!/usr/bin/env bash
# Run from any directory. The kernel replay is part of the default check.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--nanoda) ;;
  *) echo 'Usage: bash verify.sh [--nanoda]' >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
logs=$(mktemp -d "${TMPDIR:-/tmp}/unconditional.XXXXXXXX")
printf 'Logs in %s\n' "$logs"
run_step() {
  local label="$1" start=$SECONDS status=0
  shift
  "$@" >"$logs/$label.log" 2>&1 || status=$?
  printf '%s elapsed=%ss exit=%s\n' "$label" "$((SECONDS-start))" "$status" | tee -a "$logs/times.log"
  if [ "$status" != 0 ]; then
    tail -60 "$logs/$label.log" >&2
    exit "$status"
  fi
}
run_step version lake env lean --version
cat "$logs/version.log"
run_step build lake --wfail build
tail -1 "$logs/build.log"
run_step declarations lake env lean -DwarningAsError=true checks/Statements.lean
run_step dependencies lake env lean -DwarningAsError=true --run checks/Dependencies.lean
cat "$logs/dependencies.log"
run_step replay lake env lean -DwarningAsError=true --run checks/Replay.lean
cat "$logs/replay.log"
if [ "${1:-}" = --nanoda ]; then
  targets=()
  while IFS= read -r target; do
    if [ -n "$target" ]; then targets+=("$target"); fi
  done < checks/targets.txt
  cp checks/nanoda.json "$logs/"
  export_proofs() {
    lake env leanexport Unconditional -- "${targets[@]}" > "$logs/proof.ndjson"
  }
  check_export() {
    (cd "$logs" && nanoda_bin nanoda.json)
  }
  run_step export export_proofs
  run_step nanoda check_export
  tail -1 "$logs/nanoda.log"
fi
