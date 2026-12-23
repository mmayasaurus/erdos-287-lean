# Window 194 (2026-12-23)
Lean 4.37.1 verifies `Erdos287.gap_at_least_three_w194`, extending the continuous finite exclusion to approximately **1.0085569883075541238 × 10^3281**, 2.312 times W193. The full conjecture remains open.

The candidate is a fresh adjacent pair found by the prime-power search (seed 11). Exact primality witnesses, overlap, harmonic bounds and the joined theorem are checked by Lean. Only the standard axioms propext, Classical.choice, Quot.sound occur.

Restore the previous W193 proof dependencies, then run `lake env lean --tstack=131072 -R . W194.lean` with the existing LEAN_PATH. The precise endpoint is in the theorem and JSON. This chain builds on the certificate by @sloan111 in Open Math Agents PR #333331, integrated and extended in this project.
