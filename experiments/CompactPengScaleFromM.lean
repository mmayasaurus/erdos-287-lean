import CompactPengScaleReduced
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
namespace Erdos287.CompactPole
/-- From the improved double-exponential reference endpoint to
the analytic inequality for all variables at its quarter-scale. -/
theorem compact_peng_scale_from_M (k:ℕ) (A B x:ℝ) (hk:12≤k)
    (hA:A≤(2:ℝ)^(3*k^6)) (hB:B≤(2:ℝ)^(3*k^6))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    (2:ℝ)^(k^8+4)*(A+B+Real.log (2+Real.log x))≤(Real.log x)^(1/1000:ℝ) := by
  apply compact_peng_scale_reduced k A B (Real.log x) hk hA hB
  have hlog:=Real.log_le_log (by positivity : 0<((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)) hx
  rw [Real.log_rpow (by positivity),Real.log_pow,Nat.cast_pow,Nat.cast_ofNat] at hlog
  have h2:1/2≤Real.log 2:=by linarith [Real.log_two_gt_d9]
  have hp:1024*k^8-3+3=1024*k^8:=by
    have hk8:0<k^8:=by positivity
    omega
  have hE:(2:ℝ)^(1024*k^8)=8*(2:ℝ)^(1024*k^8-3):=by
    rw [←hp,pow_add]
    norm_num
    ring
  rw [hE] at hlog
  nlinarith [mul_nonneg (show 0≤(2:ℝ)^(1024*k^8-3) by positivity) (show 0≤Real.log 2-1/2 by linarith)]

#print axioms compact_peng_scale_from_M
end Erdos287.CompactPole
