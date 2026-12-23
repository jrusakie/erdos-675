#!/usr/bin/env bash
# The optional --fresh flag includes the imported Lean and Mathlib modules.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
cd "$(dirname "$0")"
python3 -I experiments/verify.py
python3 -I experiments/conic.py
python3 -I experiments/sharp.py
cd lean
lean --version
lake build Erdos675
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean -DautoImplicit=false Check.lean | tee "$log"
python3 - "$log" <<'PY'
import re
import sys

with open(sys.argv[1], encoding="utf-8") as source:
    source_text = source.read()
    got = re.findall(r"'(.*?)' depends on axioms: \[(.*?)\]", source_text)
    got += [(name, "") for name in re.findall(r"'(.*?)' does not depend on any axioms", source_text)]
expected = {
    "Erdos675.Sharp.triple",
    "Erdos675.Sharp.one",
    "Erdos675.Sharp.two",
    "Erdos675.Sharp.five",
    "Erdos675.Sharp.ten",
    "Erdos675.Sharp.four_offsets",
    "Erdos675.Conic.low",
    "Erdos675.Conic.high",
    "Erdos675.Conic.separate",
    "Erdos675.Conic.gap",
    "Erdos675.Conic.cutoff",
    "Erdos675.Conic.dilate",
    "Erdos675.erdos_675.parts.ii",
    "Erdos675.erdos_675.both",
    "Erdos675.few_small",
    "Erdos675.stage_exists",
    "Erdos675.U_sparse",
    "Erdos675.separate",
    "Erdos675.valuation_return",
    "Erdos675.valuation_transfer",
    "Erdos675.multiplicative_return",
    "Erdos675.both_colours",
    "Erdos675.sparse_recolouring",
    "Erdos675.exception_sparse",
    "Erdos675.E_subset_relaxed",
    "Erdos675.agree_initial",
    "Erdos675.relaxed_returns",
    "Erdos675.pell_period",
    "Erdos675.nine_return",
    "Erdos675.nine_multiples",
    "Erdos675.witnesses",
    "Erdos675.even_powers",
    "Erdos675.Sieve.upper_lower",
    "Erdos675.Sieve.signed_minorant",
    "Erdos675.Sieve.spectral_discrepancy",
    "Erdos675.Sieve.balanced_cancellation",
    "Erdos675.Sieve.pairing_vanishes",
    "Erdos675.Sieve.restrict_modes",
    "Erdos675.Sieve.exceptional_bound",
    "Erdos675.Sieve.effective_survivor",
    "Erdos675.Sieve.prime_sieve",
    "Erdos675.Kernel.orthogonal",
    "Erdos675.Kernel.square_mass",
    "Erdos675.Kernel.projection_at_hit",
    "Erdos675.Kernel.boundary_mass",
    "Erdos675.Kernel.projected_cost",
    "Erdos675.Kernel.projected_minorant",
    "Erdos675.Kernel.budget_closed",
    "Erdos675.Kernel.boundary_window",
}
if {name for name, _ in got} != expected:
    raise SystemExit("Missing conclusion in the axiom report")
for name, axioms in got:
    if axioms and not set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axioms in " + name)
print("Axiom lists checked.")
PY
lake env leanchecker -v Erdos675
echo "Replay of all local modules passed."
if [[ "${1:-}" = --fresh ]]; then
  lake env leanchecker --fresh -v Erdos675
  echo "Transitive replay passed."
fi
