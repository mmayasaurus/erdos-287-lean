import LargePoleGridData
import LargePoleGridHighFast
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem lp_complete : digitComplete (lpPairs.map fun z=>(lpWeight z,1)) := by
  simp [lpPairs,lpWeight,digitComplete,digitSpan]
theorem lp_span : digitSpan (lpPairs.map fun z=>(lpWeight z,1))=21077 := by decide +kernel
theorem lp_weights : ∀ z∈lpPairs.toFinset,
    (∑ d∈lpV z,(1:ℚ)/d)-(∑ d∈lpU z,(1:ℚ)/d)=lpWeight z*(1/3326400:ℚ) := by decide +kernel
theorem lp_power : ∀ d∈lpP,boundedPrimePowers d 800 := by
  intro d hd p hp
  have hh : ∀ n∈lpP,0<n∧n≤1600∧n∈lpA := by decide +kernel
  obtain ⟨h0,hM,hA⟩:=hh d hd
  have hD : d∣Nat.lcmUpto 800 := by
    by_cases h:d≤800
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h0,h⟩)
    · obtain ⟨hu,hv,huB,hvB,hcop,he⟩:=lp_factor_cert d (by omega) hM hA
      rw [←he]
      exact hcop.mul_dvd_of_dvd_of_dvd (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hu,huB⟩)) (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hv,hvB⟩))
  have hle:=((Nat.factorization_le_iff_dvd h0.ne' (Nat.lcmUpto_ne_zero 800)).2 hD) p
  rw [Nat.factorization_lcmUpto 800 hp] at hle
  exact (Nat.pow_le_pow_right hp.pos hle).trans (Nat.pow_log_le_self p (by decide))
theorem lp_disjoint : (↑lpPairs.toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
    (fun z=>lpU z∪lpV z) := by
  intro x hx y hy hne
  have h : ∀ x∈lpPairs.toFinset,∀ y∈lpPairs.toFinset,
      x≠y → Disjoint (lpU x∪lpV x) (lpU y∪lpV y) := by decide +kernel
  exact h x hx y hy hne
theorem lp_same_count : ∀ z∈lpPairs.toFinset,(lpU z).card=(lpV z).card := by decide +kernel
#print axioms lp_weights
#print axioms lp_disjoint
end Erdos287
