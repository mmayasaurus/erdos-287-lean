# Window 195 (2026-12-23)
Lean 4.37.1 verifies `Erdos287.gap_at_least_three_w195`, extending the continuous finite exclusion to approximately **1.0907565990205948914 × 10^3281**, 8.15% past W194. The full conjecture remains open.

Reusing the first W194 prime as a hub yields a new adjacent multiple pair, with the second prime certified by the exact half-order witness. Lean checks both prime certificates, overlap, harmonic bounds, and the joined theorem. Only the standard axioms propext, Classical.choice, Quot.sound occur.

Restore the W194 proof dependencies, then run `lake env lean --tstack=131072 -R . W195.lean` with the existing LEAN_PATH. The exact endpoint is in the theorem and JSON. The underlying chain builds on the certificate by @sloan111 in Open Math Agents PR #333331.
