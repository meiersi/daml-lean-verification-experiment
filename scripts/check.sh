#!/usr/bin/env bash
# The single gate. Every commit passes it. Steps, in order:
#   1. lake build, warning-free (except `declaration uses 'sorry'`, which the
#      trust gate restricts to pending properties)
#   2. lake test: transfer tests (#guard) and statement/axiom pins (#guard_msgs)
#   3. source gates: trust surface, citations (scripts/lint.py)
#   4. Daml Script tests: `dpm test` in every daml/*/ project, warning-free
# Usage: scripts/check.sh [--no-daml]
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"
log="$root/.lake/check"; mkdir -p "$log"
fail=0
step() { printf '\n== %s\n' "$1"; }
bad() { echo "FAIL: $1"; fail=1; }

warnings() {  # warnings in a build log, except sorry warnings
  grep -E '(^|: )warning:' "$1" | grep -vE "declaration uses .sorry." || true
}

step "lake build"
if lake build >"$log/build.log" 2>&1; then
  w="$(warnings "$log/build.log")"; [[ -z "$w" ]] && echo ok || { echo "$w"; bad "build warnings"; }
else tail -40 "$log/build.log"; bad "lake build"; fi

step "lake test"
if lake test >"$log/test.log" 2>&1; then
  w="$(warnings "$log/test.log")"; [[ -z "$w" ]] && echo ok || { echo "$w"; bad "test warnings"; }
else tail -40 "$log/test.log"; bad "lake test"; fi

step "source gates"
python3 -I scripts/lint.py || bad "source gates"

if [[ "${1:-}" != "--no-daml" ]]; then
  for proj in daml/*/daml.yaml; do
    [[ -e "$proj" ]] || continue
    d="$(dirname "$proj")"; step "dpm test ($d)"
    dlog="$log/$(basename "$d").log"
    if (cd "$d" && dpm test) >"$dlog" 2>&1; then
      w="$(grep -A3 'warning:' "$dlog" || true)"
      [[ -z "$w" ]] && echo ok || { echo "$w"; bad "Daml warnings in $d"; }
    else tail -40 "$dlog"; bad "dpm test in $d"; fi
  done
fi

echo; [[ $fail == 0 ]] && echo "check: all green" || echo "check: FAILED"
exit $fail
