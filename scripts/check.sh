#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
lake --wfail build Minimal

# Register advertised capstones here using their fully qualified Lean names.
capstones=(
  Minimal.Geometry.regular_pentagon_reflection_card_le_five
  Minimal.Geometry.regular_pentagon_five_nonsingular_solutions
  Minimal.Geometry.regular_pentagon_74114_minimal_integer
  Minimal.Geometry.regular_triangle_coneVolume_unique
  Minimal.Geometry.regular_square_coneVolume_continuum
  Minimal.Geometry.rational_five_normals_general_position
  Minimal.Geometry.seven_distinct_nonsingular_pentagons
)
capstones+=("$@")
if [[ -z ${capstones[0]+set} ]]; then
  exit 0
fi

work=$(mktemp -d)
audit="$work/MinimalAxiomAudit.lean"
trap 'unlink "$audit" && rmdir "$work"' EXIT
printf 'import Minimal\n' > "$audit"

identifier="^[[:alpha:]_][[:alnum:]_']*(\.[[:alpha:]_][[:alnum:]_']*)*$"
for capstone in "${capstones[@]}"; do
  if [[ ! $capstone =~ $identifier ]]; then
    printf 'Invalid capstone name: %s\n' "$capstone" >&2
    exit 1
  fi
  printf '#print axioms %s\n' "$capstone" >> "$audit"
done

if ! output=$(lake env lean -DwarningAsError=true "$audit" 2>&1); then
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"
# Lean wraps a long axiom list onto continuation lines that begin with one space.
reports=${output//$'\n '/ }

for capstone in "${capstones[@]}"; do
  report=$(grep -F -- "'$capstone' " <<< "$reports" || true)
  if [[ $report == "'$capstone' does not depend on any axioms" ]]; then
    continue
  fi

  prefix="'$capstone' depends on axioms: ["
  if [[ $report != "$prefix"*']' || $report == *$'\n'* ]]; then
    printf 'Expected one axiom report for %s\n' "$capstone" >&2
    exit 1
  fi

  axioms=${report#"$prefix"}
  IFS=, read -r -a dependencies <<< "${axioms%]}"
  for dependency in "${dependencies[@]}"; do
    case "${dependency//[[:space:]]/}" in
      propext|Classical.choice|Quot.sound) ;;
      *)
        printf 'Unexpected axiom for %s: %s\n' "$capstone" "$dependency" >&2
        exit 1
        ;;
    esac
  done
done
