#!/usr/bin/env bash
# Recheck an explicit proof export or compare the main theorems with a
# separate statement template. Requires the Linux release toolchain and bwrap.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-all}" in
  all|check|comparator) mode=${1:-all} ;;
  *) echo 'Usage: bash checks/paranoid.sh [check|comparator|all]' >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lbin="$(lean --print-prefix)/bin"
export PATH="$lbin:$PATH"
command -v bwrap >/dev/null || { echo 'Install bubblewrap first.' >&2; exit 1; }
lake --wfail build
work=$(mktemp -d "$PWD/.lake/paranoid.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
lean_path=$(lake env printenv LEAN_PATH)

# Quotient declarations, permitted axioms and primitive targets in Lake 4.36.
quot=(Quot Quot.mk Quot.lift Quot.ind)
extra=(propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
  semiOutParam outParam)

if [[ $mode != comparator ]]; then
  mapfile -t targets < checks/targets.txt
  (( ${#targets[@]} > 0 ))
  echo "Exporting ${#targets[@]} targets and their dependencies from Unconditional"
  LEAN_PATH="$lean_path" "$lbin/leanexport" Unconditional -- \
    "${quot[@]}" "${targets[@]}" "${extra[@]}" > "$work/solution.ndjson"
  lake check --from-export "$work/solution.ndjson" --paranoid
  echo 'lake check --paranoid passed'
fi

if [[ $mode != check ]]; then
  # The template has three intentional sorry proofs. It is not a Lake target.
  # Only the reference is pre-exported. Lake builds and exports the solution.
  cp checks/Challenge.lean.in "$work/Challenge.lean"
  lake env lean --root="$work" -o "$work/Challenge.olean" "$work/Challenge.lean"
  LEAN_PATH="$work:$lean_path" "$lbin/leanexport" Challenge -- \
    "${quot[@]}" Unconditional.theorem11 Unconditional.theorem12 Unconditional.main \
    "${extra[@]}" > "$work/challenge.ndjson"
  lake comparator --config checks/comparator.json \
    --challenge-from-export "$work/challenge.ndjson" --paranoid
  echo 'lake comparator --paranoid passed'
fi
