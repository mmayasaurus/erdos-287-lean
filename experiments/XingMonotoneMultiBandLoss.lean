import XingMonotoneReserveSupport
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Any disjoint union of sites on missing log-height rows can be
removed from the monotone reserve, costing exactly their mass
and at least their cardinality divided by M. -/
theorem xing_monotone_multiband_loss (A T U P I F:Finset ℕ) (M K:ℕ)
    (p e H:ℕ→ℕ)
    (hA:A⊆U) (hT:T⊆U) (hd:Disjoint A T) (hpool:T⊆P) (hF:F⊆P) (hP:P⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hp:∀ i∈I,(p i).Prime∧0<e i∧¬p i^e i∣K∧M/(p i^e i)≤H i∧0<H i∧7*(H i:ℝ)<Real.log (p i:ℝ))
    (hFrow:∀ n∈F,∃ i∈I,p i^e i∣n)
    (hgrid:(-(∑ n∈T,(1:ℚ)/n)).den∣K):
    (∑ n∈T,(1:ℚ)/n)+(F.card:ℚ)/M≤∑ n∈P,(1:ℚ)/n := by
  have hs:T⊆P\F:=by
    intro n hn
    refine Finset.mem_sdiff.mpr ⟨hpool hn,?_⟩
    intro hf
    obtain ⟨i,hi,hdiv⟩:=hFrow n hf
    exact xing_monotone_reserve_support A T U I M K p e H hA hT hd hU hp hgrid n hn i hi hdiv
  have h1:∑ n∈T,(1:ℚ)/n≤∑ n∈P\F,(1:ℚ)/n:=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun n hn hnT=>by positivity)
  have hf:(F.card:ℚ)/M≤∑ n∈F,(1:ℚ)/n:=by
    calc
      _=∑ n∈F,(1:ℚ)/M:=by simp [div_eq_mul_inv]
      _≤_:=Finset.sum_le_sum (fun n hn=>by
        have hh:=hU n (hP (hF hn))
        have h0:(0:ℚ)<n:=by exact_mod_cast hh.1
        have h1:(n:ℚ)≤M:=by exact_mod_cast hh.2
        exact one_div_le_one_div_of_le h0 h1)
  have hs:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) hF
  linarith
#print axioms xing_monotone_multiband_loss
end
end Erdos287
