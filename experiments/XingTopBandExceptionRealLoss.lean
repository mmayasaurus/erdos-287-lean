import XingTopBandDensityExceptionLoss
open scoped BigOperators
namespace Erdos287
/-- Missing pool sites subtract at most E.card/M from the proved
logarithmic loss. This permits arbitrary exceptions, not just
arithmetically defined ones. -/
theorem xing_top_band_exception_real_loss :
    ∃ B:ℕ,∀ M≥B,∀ K Y a:ℕ,∀ A T P E:Finset ℕ,
      0<a→3*a≤2*M→3*Y≤M→
      A⊆Finset.Icc a M→T⊆Finset.Icc a M→P⊆Finset.Icc a M→Disjoint A T→T⊆P→
      (∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      (∀ p:ℕ,p.Prime→M<3*p→2*p≤M→2*p∉E→2*p∈P)→
      (-(∑ n∈T,(1:ℚ)/n)).den∣K→
      ((∑ n∈T,(1:ℚ)/n):ℝ)+1/(12*Real.log M)-(E.card:ℝ)/M≤((∑ n∈P,(1:ℚ)/n):ℝ) := by
  obtain ⟨B,hB⟩:=xing_top_band_density_exception_loss
  refine ⟨max B 2,?_⟩
  intro M hM K Y a A T P E ha haM hYM hA hT hP hd hpool hK hband hg
  obtain ⟨F,hF,hcount,hcap⟩:=hB M ((le_max_left _ _).trans hM) K Y a A T P E ha haM hYM hA hT hP hd hpool hK hband hg
  have hM2:2≤M:=(le_max_right _ _).trans hM
  have hMpos:(0:ℝ)<M:=by positivity
  have hlog:0<Real.log (M:ℝ):=Real.log_pos (by exact_mod_cast (show 1<M by omega))
  have hpen:1/(12*Real.log (M:ℝ))≤((F.card:ℝ)+E.card)/M:=by
    apply (div_le_div_iff₀ (by positivity : (0:ℝ)<12*Real.log M) hMpos).mpr
    nlinarith
  rw [add_div] at hpen
  have hcap':((∑ n∈T,(1:ℚ)/n):ℝ)+(F.card:ℝ)/M≤((∑ n∈P,(1:ℚ)/n):ℝ):=by
    have hh := (Rat.cast_le (K:=ℝ)).mpr hcap
    push_cast at hh ⊢
    exact hh
  linarith
#print axioms xing_top_band_exception_real_loss
end Erdos287
