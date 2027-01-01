import XingVariableCarrierActual
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 500000

/-- A simpler integer threshold comparison. The explicit variable supply
fits into the square-root smoothness cutoff whenever z/log₂(z) is
below half the log-scale of Y. -/
theorem xing_variable_threshold_compare (w z y:ℕ)
    (hj:Nat.log 2 z+1≥w) (hw:0<w)
    (hy:2*(z/w+1)≤y) :
    2^(2*(z/(Nat.log 2 z+1)+1))≤2^y := by
  have hdiv:z/(Nat.log 2 z+1)≤z/w:=Nat.div_le_div_left hj hw
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left 2 (Nat.add_le_add_right hdiv 1)).trans hy)

#print axioms xing_variable_threshold_compare
end Erdos287
