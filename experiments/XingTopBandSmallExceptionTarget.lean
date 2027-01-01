import XingTopBandExceptionRealLoss
open scoped BigOperators
namespace Erdos287
/-- Even a reserve missing up to M/(24 log M) sites retains at least
half the logarithmic loss. The old purely geometric mass crossing
criterion then fails whenever its slack is smaller than this loss. -/
theorem xing_top_band_small_exception_target :
    ∃ B:ℕ,∀ M≥B,∀ K Y a:ℕ,∀ A T P E:Finset ℕ,
      0<a→3*a≤2*M→3*Y≤M→
      A⊆Finset.Icc a M→T⊆Finset.Icc a M→P⊆Finset.Icc a M→Disjoint A T→T⊆P→
      (∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      (∀ p:ℕ,p.Prime→M<3*p→2*p≤M→2*p∉E→2*p∈P)→
      (-(∑ n∈T,(1:ℚ)/n)).den∣K→
      (E.card:ℝ)/M≤1/(24*Real.log M)→
      ((∑ n∈A,(1:ℚ)/n):ℝ)+((∑ n∈P,(1:ℚ)/n):ℝ)<1+1/(24*Real.log M)→
      (∑ n∈A∪T,(1:ℚ)/n)≠1 := by
  obtain ⟨B,hB⟩:=xing_top_band_exception_real_loss
  refine ⟨max B 2,?_⟩
  intro M hM K Y a A T P E ha haM hYM hA hT hP hd hpool hK hband hg hE hcap he
  have hM2:2≤M:=(le_max_right _ _).trans hM
  have hlog:0<Real.log (M:ℝ):=Real.log_pos (by exact_mod_cast (show 1<M by omega))
  have hh:=hB M ((le_max_left _ _).trans hM) K Y a A T P E ha haM hYM hA hT hP hd hpool hK hband hg
  have heq:1/(12*Real.log (M:ℝ))=2*(1/(24*Real.log (M:ℝ))):=by field_simp <;> norm_num
  rw [heq] at hh
  rw [Finset.sum_union hd] at he
  have he' := congrArg (fun q:ℚ => (q:ℝ)) he
  push_cast at he'
  linarith
#print axioms xing_top_band_small_exception_target
end Erdos287
