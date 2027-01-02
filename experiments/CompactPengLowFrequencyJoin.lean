import CompactPengCappedTailMeasurable
import Mathlib.Tactic
namespace Erdos287.CompactPole
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

theorem compact_ratio_norm_le_three {z:ℂ} {e:ℝ}
    (h:‖z-1‖≤e) (he:e≤2) : ‖z‖≤3:=by
  have hn:=norm_sub_norm_le z (1:ℂ)
  rw [norm_one] at hn
  linarith

theorem compact_triple_ratio_error {A B C:ℂ} {a b c:ℝ}
    (ha:‖A-1‖≤a) (hb:‖B-1‖≤b) (hc:‖C-1‖≤c)
    (hB:‖B‖≤3) (hC:‖C‖≤3) : ‖A*B*C-1‖≤9*a+3*b+c:=by
  have he:A*B*C-1=(A-1)*B*C+(B-1)*C+(C-1):=by ring
  rw [he]
  apply ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
  rw [norm_mul,norm_mul,norm_mul]
  have ha0:0≤a:=(norm_nonneg _).trans ha
  have hb0:0≤b:=(norm_nonneg _).trans hb
  have h1:=mul_le_mul ha hB (norm_nonneg _) ha0
  have h2:=mul_le_mul h1 hC (norm_nonneg _) (by positivity : 0≤a*3)
  have h3:=mul_le_mul hb hC (norm_nonneg _) hb0
  nlinarith

/-- The three actual low-frequency error budgets, when verified
individually, yield the same coefficient as Peng's bound. -/
theorem compact_totient_low_frequency_join (k U D:ℕ) (θ:ℝ)
    (hk:1≤k) (hU:6≤Real.log U) (hθ:0≤θ)
    (hsmallZ:100*(k:ℝ)*θ≤1)
    (hsmallP:16*(k:ℝ)*(2*Real.log U+Real.log D)*θ≤1)
    (C Z P:ℂ)
    (hC:‖C-1‖≤100*(k:ℝ)^2/U)
    (hZ:‖Z-1‖≤200*(k:ℝ)*θ)
    (hP:‖P-1‖≤32*(k:ℝ)*(2*Real.log U+Real.log D)*θ) :
    ‖C*Z*P-1‖≤1000*(k:ℝ)^2*((U:ℝ)⁻¹+(1+Real.log U+Real.log D)*θ):=by
  have hZnorm:=compact_ratio_norm_le_three hZ (by linarith)
  have hPnorm:=compact_ratio_norm_le_three hP (by linarith)
  apply (compact_triple_ratio_error hC hZ hP hZnorm hPnorm).trans
  have hkR:(1:ℝ)≤k:=by exact_mod_cast hk
  have hk0:(0:ℝ)≤k:=by positivity
  have hlu:0≤Real.log U:=by linarith
  have hld:=Real.log_natCast_nonneg D
  have hk2:(k:ℝ)≤(k:ℝ)^2:=by nlinarith
  have hcoeff:600*(k:ℝ)+32*k*(2*Real.log U+Real.log D)≤
      1000*(k:ℝ)^2*(1+Real.log U+Real.log D):=by
    calc
      _≤1000*(k:ℝ)*(1+Real.log U+Real.log D):=by nlinarith [mul_nonneg hk0 hlu,mul_nonneg hk0 hld]
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 (by norm_num)) (by positivity)
  have hm:=mul_le_mul_of_nonneg_right hcoeff hθ
  have hUinv:0≤(U:ℝ)⁻¹:=by positivity
  simp only [div_eq_mul_inv]
  nlinarith [mul_nonneg (sq_nonneg (k:ℝ)) hUinv]

#print axioms compact_totient_low_frequency_join
end Erdos287.CompactPole
