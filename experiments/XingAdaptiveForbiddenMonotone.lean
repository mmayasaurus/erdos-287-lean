import XingAdaptiveForbiddenSet
import XingShortForbiddenSet
import XingLogTopShortRow
open scoped BigOperators
namespace Erdos287
/-- The adaptive budget strictly extends the logarithmic criterion:
using K=J recovers every previously forbidden position. -/
theorem xing_short_subset_adaptive (a M Y J:ℕ) (hJ:0<J):
    xingShortForbidden a M Y J ⊆ xingAdaptiveForbidden a M Y J := by
  classical
  intro n hn
  obtain ⟨hi,p,e,hp,he,hy,hm,hmax,hj,hjp,hlog,hd⟩:=Finset.mem_filter.mp hn
  have hJp:(0:ℝ)<J:=by exact_mod_cast hJ
  have hCp:(0:ℝ)<Nat.lcmUpto J:=by exact_mod_cast Nat.lcmUpto_pos J
  have hpsi:=Chebyshev.psi_le_const_mul_self (x:=(J:ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto J] at hpsi
  have h4:Real.log 4<2:=by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    have h:=Real.log_lt_sub_one_of_pos (x:=2) (by norm_num) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlogJ:Real.log (J:ℝ)≤(J:ℝ):=by linarith [Real.log_le_sub_one_of_pos hJp]
  have hsum:Real.log ((J:ℝ)*(Nat.lcmUpto J:ℝ))<Real.log (p:ℝ):=by
    rw [Real.log_mul hJp.ne' hCp.ne']
    nlinarith [mul_lt_mul_of_pos_right h4 hJp]
  have hprod:(J:ℝ)*(Nat.lcmUpto J:ℝ)<p:=(Real.log_lt_log_iff (mul_pos hJp hCp) (by exact_mod_cast hp.pos)).mp hsum
  exact Finset.mem_filter.mpr ⟨hi,p,e,J,hp,he,hy,hm,hmax,hJ,le_rfl,hj,hjp,by exact_mod_cast hprod,hd⟩

#print axioms xing_short_subset_adaptive
end Erdos287
