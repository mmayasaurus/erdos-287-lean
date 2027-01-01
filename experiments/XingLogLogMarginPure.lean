import XingIntegralEndpointLogLog
open scoped BigOperators
namespace Erdos287
/-- For large endpoints, the boundary term 1/a can be absorbed into
half the logarithmic defect using a>M/8, yielding a clean strict
lower endpoint-ratio improvement. -/
theorem xing_loglog_lower_clean :
    ∃ B:ℕ,∀ M≥B,∀ a:ℕ,∀ ys:List ℕ,
      Counterexample (a::ys)→(a::ys).getLast (by simp)=M→
      1+((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ)/(128*Real.log M)≤
        Real.log (M:ℝ)-Real.log (a:ℝ) := by
  obtain ⟨B,hB⟩:=xing_counterexample_loglog_lower
  have he:∀ᶠ M:ℕ in Filter.atTop, (1024:ℝ)*Real.log (M:ℝ)≤M:=by
    have h:= (Real.isLittleO_log_id_atTop.const_mul_left (1024:ℝ)).bound (show (0:ℝ)<1 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h,Filter.eventually_ge_atTop (2:ℕ)] with M hm hm2
    simp only [id_eq] at hm
    have hl:0≤Real.log (M:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤M by omega))
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) hl),Real.norm_of_nonneg (by positivity)] at hm
    linarith
  obtain ⟨C,hC⟩:=Filter.eventually_atTop.mp he
  refine ⟨max (max B C) (2^512),?_⟩
  intro M hM a ys hx hm
  have hM':2^512≤M:=(le_max_right _ _).trans hM
  have hB':B≤M:=(le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hC':C≤M:=(le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have ha:0<a:=by have:=hx.2.1 a (by simp);omega
  have haR:(0:ℝ)<a:=by exact_mod_cast ha
  have hM0:(0:ℝ)<M:=by exact_mod_cast (show 0<M by omega)
  have hlog:0<Real.log (M:ℝ):=Real.log_pos (by exact_mod_cast (show 1<M by omega))
  have hN:1≤Nat.log 2 (Nat.log 2 M)-8:=by
    have hL:512≤Nat.log 2 M:=Nat.le_log_of_pow_le (by decide) hM'
    have hR:9≤Nat.log 2 (Nat.log 2 M):=Nat.le_log_of_pow_le (by decide) (by simpa using hL)
    omega
  have hN':(1:ℝ)≤((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ):=by exact_mod_cast hN
  have hspan:(M:ℝ)<8*a:=by exact_mod_cast (counterexample_endpoint_bounds a M ys hx hm).1
  have hbound:(a:ℝ)⁻¹≤((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ)/(128*Real.log M):=by
    rw [←one_div]
    apply (div_le_div_iff₀ haR (by positivity)).mpr
    nlinarith [hC M hC',mul_le_mul_of_nonneg_right hN' haR.le]
  have h:=hB M hB' a ys hx hm
  rw [show (((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ))/(64*Real.log M)=
    2*((((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ))/(128*Real.log M)) by ring] at h
  linarith
#print axioms xing_loglog_lower_clean
end Erdos287
