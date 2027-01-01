import XingTopBandDensityRealLoss
open scoped BigOperators
namespace Erdos287
/-- A reserve that barely crosses one before arithmetic loses
cannot supply an exact sum-one monotone correction. -/
theorem xing_top_band_density_target_cap :
    ∃ B:ℕ,∀ M≥B,∀ K Y a:ℕ,∀ A T P:Finset ℕ,
      0<a→3*a≤2*M→3*Y≤M→
      A⊆Finset.Icc a M→T⊆Finset.Icc a M→P⊆Finset.Icc a M→Disjoint A T→T⊆P→
      (∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      (∀ p:ℕ,p.Prime→M<3*p→2*p≤M→2*p∈P)→
      (-(∑ n∈T,(1:ℚ)/n)).den∣K→
      ((∑ n∈A,(1:ℚ)/n):ℝ)+((∑ n∈P,(1:ℚ)/n):ℝ)<1+1/(12*Real.log M)→
      (∑ n∈A∪T,(1:ℚ)/n)≠1 := by
  obtain ⟨B,hB⟩:=xing_top_band_density_real_loss
  refine ⟨B,?_⟩
  intro M hM K Y a A T P ha haM hYM hA hT hP hd hpool hK hband hg hcap he
  have hh:=hB M hM K Y a A T P ha haM hYM hA hT hP hd hpool hK hband hg
  rw [Finset.sum_union hd] at he
  have he' := congrArg (fun q:ℚ => (q:ℝ)) he
  push_cast at he'
  linarith
#print axioms xing_top_band_density_target_cap
end Erdos287
