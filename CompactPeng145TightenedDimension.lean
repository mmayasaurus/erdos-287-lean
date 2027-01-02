import CompactPengKernelCombined
import Mathlib.Tactic
namespace Erdos287.CompactPole
/-- The 145-group moment budget with the original sieve parameters,
but a tighter kernel. This is parameter arithmetic, not the
analytic sieve theorem or a revised upper cutoff. -/
theorem compact_145_moment_margin : 
    (145:ℝ)*(1+1/100000)/(58700*(1-1/100000)*(1-1/10000000)) +
    (2/(10767/20000)+3/10000+1/100000)*(1+1/100000)*(1+1/10000000)/
      ((1-1/100000)^2*(1-1/10000000)^2) < 145/39 := by norm_num

theorem compact_145_dimension_T (k : ℝ) (hk:1<k)
    (hlog: 59340000000 ≤ Real.log k) :
    58700 < (99/100)*(1/1000000)*Real.log k/(1-k⁻¹) := by
  have hpos:0<k:=by linarith
  have hi:0<k⁻¹:=inv_pos.mpr hpos
  have hil:k⁻¹<1:=(inv_lt_one₀ hpos).2 hk
  apply (lt_div_iff₀ (by linarith : 0<1-k⁻¹)).2
  nlinarith only [hlog,hi]

/-- A symbolic exponent of 86 billion suffices for the tightened kernel
T budget; the previous replay used 95 billion. -/
theorem compact_145_exp86 (E:ℕ) (hE:86000000000≤E) (k : ℝ) (hk:k = 145 * (2:ℝ)^E) :
    58700 < (99/100)*(1/1000000)*Real.log k/(1-k⁻¹) := by
  have h2:1≤(2:ℝ)^E:=one_le_pow₀ (by norm_num)
  have h1:1<k:=by rw [hk];nlinarith
  apply compact_145_dimension_T k h1
  rw [hk, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hl2:(69:ℝ)/100<Real.log 2:=lt_trans (by norm_num) Real.log_two_gt_d9
  have hl145:0<Real.log 145:=Real.log_pos (by norm_num)
  have he : (86000000000:ℝ) ≤ (E:ℝ) := by exact_mod_cast hE
  nlinarith only [he,hl2,hl145,mul_nonneg (show 0≤(E:ℝ) by positivity) (show 0≤Real.log 2-69/100 by linarith)]
#print axioms compact_145_moment_margin
#print axioms compact_145_exp86
end Erdos287.CompactPole
