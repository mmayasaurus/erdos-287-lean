import FourierThreshold
open scoped BigOperators
namespace Erdos287
/-- Invertible cofactors work modulo any nonzero modulus, not only a prime.
    The supplied inverse identity is required at every cofactor. -/
theorem unit_low_energy_easy (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (H:ℕ) (E:ℝ)
    (hJ:∀ j∈J,0<j ∧ j≤H ∧ (j:ZMod p)*w j=1)
    (hzero:∀ S⊆J,S.Nonempty→(∑ j∈S,w j)≠0)
    (hsize:2*(p:ℝ)<(2:ℝ)^J.card)
    (hdecay:Real.exp (-2*E)≤1/(2*(p:ℝ))) :
    ∃ t:ZMod p,t≠0 ∧
      (∑ j∈J,(((t*w j).valMinAbs:ℝ)/p)^2)<E ∧
      ∀ j∈J,(p:ℤ)∣(j:ℤ)*(t*w j).valMinAbs-(t.val:ℕ) := by
  obtain ⟨t,ht,hE⟩ := actual_zero_free_low_energy p J w E hzero
    (easy_fourier_gap p J.card E (Nat.pos_of_ne_zero (NeZero.ne p)) hsize hdecay)
  refine ⟨t,ht,hE,?_⟩
  intro j hj
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  calc
    _ = t*((j:ZMod p)*w j)-t := by ring
    _ = 0 := by rw [(hJ j hj).2.2,mul_one,sub_self]
#print axioms unit_low_energy_easy
end Erdos287
