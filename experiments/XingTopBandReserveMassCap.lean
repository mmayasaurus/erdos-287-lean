import XingExchangeTopBandDensity
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- For short top-band missing prime powers the reserve restriction
holds even for signed differences, with no logarithmic size limit. -/
theorem xing_top_band_reserve_mass_cap (A T U P F:Finset ℕ) (M K:ℕ)
    (hA:A⊆U) (hT:T⊆U) (hd:Disjoint A T) (hpool:T⊆P)
    (hU:∀ n∈U,0<n∧n≤M)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧4<p∧0<e∧M<3*p^e∧¬p^e∣K∧p^e∣n)
    (hgrid:(-(∑ n∈T,(1:ℚ)/n)).den∣K):
    (∑ n∈T,(1:ℚ)/n)≤∑ n∈P\F,(1:ℚ)/n := by
  let B:=A∪T
  have hb:B⊆U:=Finset.union_subset hA hT
  have heq:(∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)=-(∑ n∈T,(1:ℚ)/n):=by
    dsimp [B]
    rw [Finset.sum_union hd]
    ring
  have hg:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K:=by rwa [heq]
  have h:=xing_exchange_global_top_band_agree A B U F M K hA hb hU hFactor hg
  have hs:T⊆P\F:=by
    intro n hn
    refine Finset.mem_sdiff.mpr ⟨hpool hn,?_⟩
    intro hf
    exact Finset.disjoint_left.mp hd ((h n hf).mpr (Finset.mem_union_right _ hn)) hn
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun n hn hnT=>by positivity)
#print axioms xing_top_band_reserve_mass_cap
end
end Erdos287
