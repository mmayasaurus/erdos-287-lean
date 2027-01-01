import XingMonotoneGridFrozen
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- All selected sites in a monotone insertion must avoid every
missing log-height row. This directly restricts the protected
smooth reserve; arbitrary extra short-row sites cannot enlarge it. -/
theorem xing_monotone_reserve_support (A T U I:Finset ℕ) (M K:ℕ) (p e H:ℕ→ℕ)
    (hA:A⊆U) (hT:T⊆U) (hd:Disjoint A T)
    (hU:∀ n∈U,0<n∧n≤M)
    (hp:∀ i∈I,(p i).Prime∧0<e i∧¬p i^e i∣K∧M/(p i^e i)≤H i∧0<H i∧7*(H i:ℝ)<Real.log (p i:ℝ))
    (hgrid:(-(∑ n∈T,(1:ℚ)/n)).den∣K):
    ∀ n∈T,∀ i∈I,¬p i^e i∣n := by
  let B:=A∪T
  have hb:B⊆U:=Finset.union_subset hA hT
  have heq:(∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)=-(∑ n∈T,(1:ℚ)/n):=by
    dsimp [B]
    rw [Finset.sum_union hd]
    ring
  have hg:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K:=by rwa [heq]
  intro n hn i hi hdiv
  obtain ⟨hpr,he,hk,hh,h0,hs⟩:=hp i hi
  have h:=xing_monotone_grid_frozen A B U M K (p i) (e i) (H i) hpr he hA hb hU hk hh h0 hs hg (Or.inl Finset.subset_union_left) n (hT hn) hdiv
  exact Finset.disjoint_left.mp hd (h.mpr (Finset.mem_union_right _ hn)) hn
#print axioms xing_monotone_reserve_support
end
end Erdos287
