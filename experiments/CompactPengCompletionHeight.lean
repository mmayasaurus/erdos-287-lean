import CompactPengCompletionPayment
import Mathlib.Data.Nat.Log
namespace Erdos287.CompactPole
noncomputable def compactCompletionHeight (e x V C D:ℝ) : ℝ :=
  10*x^e*max 1 (V*C/D)
theorem compact_peng_inner_ge (k:ℕ) (x:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) : 100000≤x := by
  have h:=compact_peng_log_ge_thousand k x (by omega) hx
  have h0:0<x:=lt_of_lt_of_le (by positivity) hx
  exact ((by norm_num:(100000:ℝ)≤2^17).trans
    (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by norm_num:17≤1000))).trans
    (h.trans (Real.log_le_self h0.le))

theorem compact_peng_completion_height (k:ℕ) (x e V C D:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (he0:0≤e) (he1:e≤1) (hV:1≤V) (hC:1≤C) (hD:1≤D)
    (hVX:V≤x^3) (hCX:C≤x^3) :
    2≤compactCompletionHeight e x V C D ∧ compactCompletionHeight e x V C D≤x^10 := by
  have hxge:=compact_peng_inner_ge k x hk hx
  have hx1:1≤x:=by linarith only [hxge]
  have hx0:0<x:=by linarith only [hxge]
  have h10:10≤x:=by linarith only [hxge]
  have hepow:1≤x^e:=Real.one_le_rpow hx1 he0
  have hm1:(1:ℝ)≤max 1 (V*C/D):=le_max_left _ _
  have hpow:x^e≤x:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 he1
  have hratio:V*C/D≤x^6:=by
    apply (div_le_self (by positivity:0≤V*C) hD).trans
    convert mul_le_mul hVX hCX (by linarith only [hC]:0≤C) (pow_nonneg hx0.le 3) using 1 <;> ring
  have hm:max 1 (V*C/D)≤x^6:=max_le (one_le_pow₀ hx1) hratio
  constructor
  · unfold compactCompletionHeight
    nlinarith only [mul_le_mul hepow hm1 (by norm_num:0≤(1:ℝ)) (by linarith only [hepow])]
  · unfold compactCompletionHeight
    calc
      _≤x*x*x^6:=mul_le_mul (mul_le_mul h10 hpow (Real.rpow_nonneg hx0.le _) hx0.le) hm (by positivity) (by positivity)
      _=x^8:=by ring
      _≤_:=pow_le_pow_right₀ hx1 (by norm_num)

theorem compact_peng_scaled_log (k:ℕ) (x Z r:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hZ:1≤Z) (hZX:Z≤x^3) (hr:1≤r) (hr4:r≤4) :
    1+Real.log (r*Z)≤100*Real.log x := by
  have hZ0:0<Z:=by linarith only [hZ]
  have hr0:0<r:=by linarith only [hr]
  have hlog:=Real.log_le_log hZ0 hZX
  rw [Real.log_pow] at hlog
  have hrlog:Real.log r≤4:=(Real.log_le_self hr0.le).trans hr4
  have hv:=compact_peng_log_ge_thousand k x (by omega) hx
  have hl:1≤Real.log x:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hv
  rw [Real.log_mul hr0.ne' hZ0.ne']
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [hlog,hrlog,hl]
#print axioms compact_peng_completion_height
#print axioms compact_peng_scaled_log
end Erdos287.CompactPole
