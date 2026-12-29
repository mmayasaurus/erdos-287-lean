# Sharp bounded grid addition and the actual switch-menu limitation

Building on Li–Zhang, Improved Bounds for Unit Fractions, arXiv:2612.04037, Lemma 4.1, and the classical two-generator Frobenius conductor, SharpGridMerge proves a discrete central coverage interval for two complete translated integer-scaled grids with positive coprime steps a,b. The maximum indices A,B need only satisfy A≥b−1 and B≥a−1. Every integer t between (a−1)(b−1) and aA+bB−(a−1)(b−1) is an actual sum of two allowed choices. When both steps exceed 1 the point immediately before that central run is unrepresentable; this makes the trim sharp. The signed rational transfer permits arbitrary initial values and retains actual witnesses in both menus.

JointSwitchGridSparsity tests whether the prior gap-safe seven-switch fixture (JointSwitchFixture) provides such a run: it has exactly 128 distinct scaled sums, all congruent to the base modulo 190, but no two consecutive points of that grid. Hence a grid divisibility condition by itself cannot justify calling the merger. This is a limitation of the specific finite fixture, not an asymptotic theorem.

Replay SharpGridMerge and JointSwitchGridSparsity after their dependencies in Lean 4.37.1. All printed axioms are propext, Classical.choice, Quot.sound. Full Erdős #287 remains open.
