import FourierThreshold
import TargetFourierCount
open scoped BigOperators
namespace Erdos287
/-- Invertible cofactors work modulo any nonzero modulus, not only a prime.
    The supplied inverse identity is required at every cofactor. -/
theorem target_unit_low_energy_easy (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (H:ℕ) (E:ℝ)
    (hJ:∀ j∈J,0<j ∧ j≤H ∧ (j:ZMod p)*w j=1)
    (r:ZMod p) (hzero:∀ S⊆J,(∑ j∈S,w j)≠r)
    (hsize:2*(p:ℝ)<(2:ℝ)^J.card)
    (hdecay:Real.exp (-2*E)≤1/(2*(p:ℝ))) :
    ∃ t:ZMod p,t≠0 ∧
      (∑ j∈J,(((t*w j).valMinAbs:ℝ)/p)^2)<E ∧
      ∀ j∈J,(p:ℤ)∣(j:ℤ)*(t*w j).valMinAbs-(t.val:ℕ) := by
  obtain ⟨t,ht,hE⟩ := missing_target_low_energy p J w r E hzero
    (by have hh:=easy_fourier_gap p J.card E (Nat.pos_of_ne_zero (NeZero.ne p)) hsize hdecay; linarith)
  refine ⟨t,ht,hE,?_⟩
  intro j hj
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  calc
    _ = t*((j:ZMod p)*w j)-t := by ring
    _ = 0 := by rw [(hJ j hj).2.2,mul_one,sub_self]
#print axioms target_unit_low_energy_easy
end Erdos287
