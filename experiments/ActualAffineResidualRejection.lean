import ActualAffineRowFixture
open scoped BigOperators
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact finite row envelopes, including denominator-grid membership.
    The only enumeration is per row (128 and 64 masks). -/
theorem affine_row31_envelope :
    ∀ S∈(Finset.Icc 4 10).powerset,
      (∑ j∈S,2520/j)%31=0→
      ((∑ j∈S,(1:ℚ)/(31*j:ℕ)).den∣2520 ∧
       ∑ j∈S,(1:ℚ)/(31*j:ℕ)≤49/2520) := by decide +kernel

theorem affine_row37_envelope :
    ∀ S∈(Finset.Icc 6 11).powerset,
      (∑ j∈S,27720/j)%37=0→
      ((∑ j∈S,(1:ℚ)/(37*j:ℕ)).den∣5544 ∧
       ∑ j∈S,(1:ℚ)/(37*j:ℕ)≤60/5544) := by decide +kernel

/-- The affine proof rules out the target for the complete product
    of actual neutral row choices, without enumerating the product. -/
theorem affine_actual_residual_rejection (A B:Finset ℕ)
    (hA:A⊆Finset.Icc 4 10) (hB:B⊆Finset.Icc 6 11)
    (hzA:(∑ j∈A,2520/j)%31=0) (hzB:(∑ j∈B,27720/j)%37=0) :
    (∑ j∈A,(1:ℚ)/(31*j:ℕ))+(∑ j∈B,(1:ℚ)/(37*j:ℕ))≠811/27720 := by
  obtain ⟨ha,hma⟩ := affine_row31_envelope A (Finset.mem_powerset.mpr hA) hzA
  obtain ⟨hb,hmb⟩ := affine_row37_envelope B (Finset.mem_powerset.mpr hB) hzB
  exact actual_affine_no_target _ _ ha hb hma hmb
#print axioms affine_row31_envelope
#print axioms affine_row37_envelope
#print axioms affine_actual_residual_rejection
end Erdos287
