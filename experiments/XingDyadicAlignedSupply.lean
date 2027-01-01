import XingDyadicSupplyScales
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- An explicit scale separation guarantees a usable dyadic prime band at
every integer log-scale z, with a fixed width budget c. -/
theorem xing_aligned_scale (z r c:ℕ) (hr:0<r)
    (hz:(4*r+3)*(4*(r+c+12))≤4*z) :
    ∃ j:ℕ,4*(r+c+12)≤j ∧ z<(r+1)*j ∧ c+r+r*j+j/2+10≤z := by
  let j:=4*z/(4*r+3)
  have hf:0<4*r+3:=by omega
  have hj:4*(r+c+12)≤j:=(Nat.le_div_iff_mul_le hf).mpr (by simpa [mul_comm] using hz)
  have he:=Nat.mod_add_div (4*z) (4*r+3)
  have hm:=Nat.mod_lt (4*z) hf
  change (4*z)%(4*r+3)+(4*r+3)*j=4*z at he
  have heq:(4*r+3)*j=4*(r*j)+3*j:=by ring
  rw [heq] at he
  have heq2:(r+1)*j=r*j+j:=by ring
  refine ⟨j,hj,?_,?_⟩
  · rw [heq2]; omega
  · omega

#print axioms xing_aligned_scale
end Erdos287
