import AllPoleGridData
import AllPoleGridHigh
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem ap_complete : digitComplete (apPairs.map fun z=>(apWeight z,1)) := by
  simp [apPairs,apWeight,digitComplete,digitSpan]
theorem ap_span : digitSpan (apPairs.map fun z=>(apWeight z,1))=182 := by decide +kernel
theorem ap_weights : ∀ z∈apPairs.toFinset,
    (∑ d∈apV z,(1:ℚ)/d)-(∑ d∈apU z,(1:ℚ)/d)=apWeight z*(1/43680:ℚ) := by decide +kernel
theorem ap_power : ∀ d∈apP,boundedPrimePowers d 365 := by
  intro d hd p hp
  have hh : ∀ n∈apP,0<n∧n≤730∧n∈apA := by decide +kernel
  obtain ⟨h0,hM,hA⟩:=hh d hd
  have hD : d∣Nat.lcmUpto 365 := by
    by_cases h:d≤365
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h0,h⟩)
    · obtain ⟨hu,hv,huB,hvB,hcop,he⟩:=ap_factor_cert d (by omega) hM hA
      rw [←he]
      exact hcop.mul_dvd_of_dvd_of_dvd (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hu,huB⟩)) (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hv,hvB⟩))
  have hle:=((Nat.factorization_le_iff_dvd h0.ne' (Nat.lcmUpto_ne_zero 365)).2 hD) p
  rw [Nat.factorization_lcmUpto 365 hp] at hle
  exact (Nat.pow_le_pow_right hp.pos hle).trans (Nat.pow_log_le_self p (by decide))
theorem ap_disjoint : (↑apPairs.toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
    (fun z=>apU z∪apV z) := by
  intro x hx y hy hne
  have h : ∀ x∈apPairs.toFinset,∀ y∈apPairs.toFinset,
      x≠y → Disjoint (apU x∪apV x) (apU y∪apV y) := by decide +kernel
  exact h x hx y hy hne
theorem ap_same_count : ∀ z∈apPairs.toFinset,(apU z).card=(apV z).card := by decide +kernel
#print axioms ap_weights
#print axioms ap_disjoint
end Erdos287
