import XingMonotoneReserveSupport
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- An exact monotone grid correction cannot exceed the mass of
the reserve after all missing short-row sites have been deleted. -/
theorem xing_monotone_reserve_mass_cap (A T U P I:Finset ℕ) (M K:ℕ)
    (p e H:ℕ→ℕ)
    (hA:A⊆U) (hT:T⊆U) (hd:Disjoint A T) (hpool:T⊆P)
    (hU:∀ n∈U,0<n∧n≤M)
    (hp:∀ i∈I,(p i).Prime∧0<e i∧¬p i^e i∣K∧M/(p i^e i)≤H i∧0<H i∧7*(H i:ℝ)<Real.log (p i:ℝ))
    (hgrid:(-(∑ n∈T,(1:ℚ)/n)).den∣K):
    (∑ n∈T,(1:ℚ)/n)≤∑ n∈P.filter (fun n=>∀ i∈I,¬p i^e i∣n),(1:ℚ)/n := by
  have hs:T⊆P.filter (fun n=>∀ i∈I,¬p i^e i∣n):=by
    intro n hn
    exact Finset.mem_filter.mpr ⟨hpool hn,xing_monotone_reserve_support A T U I M K p e H hA hT hd hU hp hgrid n hn⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun n hn hnT=>by positivity)
#print axioms xing_monotone_reserve_mass_cap
end
end Erdos287
