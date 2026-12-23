# Window 196 (2026-12-23)
Lean 4.37.1 verifies `Erdos287.gap_at_least_three_w196`, extending the continuous finite exclusion to approximately **2.5876411724063954123 × 10^3281**, 2.372 times W195. The full conjecture remains open.

Fresh adjacent pair, search seed 2; exact primality witnesses, cofactor bounds, harmonic window, overlap and joined theorem checked in Lean. Only propext, Classical.choice, Quot.sound occur. Restore W195 proof dependencies, then run `lake env lean --tstack=131072 -R . W196.lean` with existing LEAN_PATH. Exact endpoint in source and JSON. Underlying chain builds on @sloan111's certificate in Open Math Agents PR #333331.
