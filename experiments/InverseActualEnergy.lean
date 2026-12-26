import ActualCenteredEnergy
import ReciprocalFrequencyProgression
open scoped BigOperators
namespace Erdos287

/-- Actual inverse-cofactor zero-sum-free row has a low-energy
    frequency whenever the explicit Fourier threshold is met.
    The modular inverse identity gives a nonzero factorization
    along the progression t+s*p for every small representative. -/
theorem inverse_cofactor_low_energy (p:ℕ) [Fact p.Prime]
    (J:Finset ℕ) (H:ℕ) (E:ℝ)
    (hJ:∀ j∈J,0<j ∧ j≤H ∧ j<p)
    (hzero:∀ S⊆J,S.Nonempty→(∑ j∈S,(j:ZMod p)⁻¹)≠0)
    (hgap:(p:ℝ)+(p-1:ℕ)*((2:ℝ)^J.card*Real.exp (-2*E))<(2:ℝ)^J.card) :
    ∃ t:ZMod p,t≠0 ∧
      (∑ j∈J,(((t*(j:ZMod p)⁻¹).valMinAbs:ℝ)/p)^2)<E ∧
      ∀ j∈J,(p:ℤ)∣(j:ℤ)*(t*(j:ZMod p)⁻¹).valMinAbs-(t.val:ℕ) := by
  letI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  obtain ⟨t,ht,hE⟩ := actual_zero_free_low_energy p J (fun j=>(j:ZMod p)⁻¹) E hzero hgap
  refine ⟨t,ht,hE,?_⟩
  intro j hj
  have hne : (j:ZMod p)≠0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hJ j hj).2.2,ZMod.val_zero] at hval
    have hjpos := (hJ j hj).1
    omega
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  field_simp <;> ring

#print axioms inverse_cofactor_low_energy
end Erdos287
