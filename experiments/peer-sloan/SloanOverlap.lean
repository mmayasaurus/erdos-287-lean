import Mathlib.Tactic
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
set_option maxHeartbeats 0
theorem sloan_overlap : (2^11893:ℕ) ≤ 13590*((6*70118286817^330-1)/5000)+1 := by decide +kernel
#print axioms sloan_overlap
