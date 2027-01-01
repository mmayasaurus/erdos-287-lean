import XingGrowingIntegralCount
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- An explicit log-log number of bands can be chosen automatically.
For large M the exponent grows at least logarithmically in log M,
not merely with an arbitrarily chosen fixed constant. -/
theorem xing_explicit_loglog_loss :
    ∃ B:ℕ,∀ M≥B,∀ a:ℕ,∀ A:Finset (Finset ℕ),
      0<a→2*a≤M→
      (∀ T∈A,T⊆Finset.Icc a M∧gapSafe T a M∧(∑ n∈T,(1:ℚ)/n)=1)→
      ∃ F⊆Finset.Icc a M,
        ((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ)*(M:ℝ)/64≤(F.card:ℝ)*Real.log M∧
        A.card*2^F.card ≤ (((Finset.Icc a M).powerset).filter (fun T=>gapSafe T a M)).card := by
  obtain ⟨B,hB⟩:=xing_growing_integral_count
  refine ⟨max B (2^256),?_⟩
  intro M hM a A ha haM hA
  have hM':2^256≤M:=(le_max_right _ _).trans hM
  have hm0:0<M:=by omega
  let L:=Nat.log 2 M
  let R:=Nat.log 2 L
  let N:=R-8
  have hL:256≤L:=Nat.le_log_of_pow_le (by decide) hM'
  have hR:8≤R:=Nat.le_log_of_pow_le (by decide) (by simpa using hL)
  have h1:2^L≤M:=Nat.pow_log_le_self 2 hm0.ne'
  have hl:0<L:=by omega
  have h2:2^R≤L:=Nat.pow_log_le_self 2 hl.ne'
  have he:2^R=256*2^N:=by
    dsimp [N]
    rw [←show 8+(R-8)=R by omega,pow_add]
    norm_num
  have hlog2:(1/2:ℝ)≤Real.log 2:=by
    have h:=Real.log_le_sub_one_of_pos (x:=1/2) (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  have hlogM: (L:ℝ)*Real.log 2≤Real.log (M:ℝ):=by
    have h: (2:ℝ)^L≤M:=by exact_mod_cast h1
    have hl:=Real.log_le_log (by positivity : 0<(2:ℝ)^L) h
    rwa [Real.log_pow] at hl
  have hsmall:(128:ℝ)*2^N≤Real.log M:=by
    have h:(256:ℝ)*2^N≤L:=by rw [he] at h2;exact_mod_cast h2
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (show (0:ℝ)≤L by positivity)]
  exact hB M ((le_max_left _ _).trans hM) N a A ha haM hsmall hA
#print axioms xing_explicit_loglog_loss
end
end Erdos287
