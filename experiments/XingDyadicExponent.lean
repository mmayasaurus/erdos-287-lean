import XingRootBandGeometry
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Choose a power-of-two prime band whose r-fold products leave a
cofactor on the scale 2^(3j/4). The alignment uses integer division
rather than a short-prime-interval estimate. -/
theorem xing_dyadic_exponent (z r:ℕ) (hr:0<r)
    (hz: (4*r+3)*(4*r+8)≤4*z) :
    ∃ j:ℕ,4*r+8≤j ∧ 4*r*j+3*j≤4*z ∧ 4*z<4*r*j+4*j := by
  let j:=4*z/(4*r+3)
  have hf:0<4*r+3:=by omega
  have hj:4*r+8≤j:=(Nat.le_div_iff_mul_le hf).mpr (by simpa [mul_comm] using hz)
  have he:=Nat.mod_add_div (4*z) (4*r+3)
  have hm:=Nat.mod_lt (4*z) hf
  change (4*z)%(4*r+3)+(4*r+3)*j=4*z at he
  have heq:(4*r+3)*j=4*r*j+3*j:=by ring
  rw [heq] at he
  refine ⟨j,hj,by omega,?_⟩
  omega

#print axioms xing_dyadic_exponent
end Erdos287
