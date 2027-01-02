import CompactPengScalePayments
import Mathlib.Tactic
namespace Erdos287.CompactPole

/-- Direct payment of the template modulus at the reduced endpoint,
comparable to Peng's general dimension version in ScaleTransfer.lean. -/
theorem compact_peng_modulus_sqrt (k:ℕ) (M D:ℝ) (hk:26≤k)
    (hM:(2:ℝ)^(2^(1024*k^8):ℕ)≤M)
    (hD:0<D) (hDb:D≤(2:ℝ)^(k^10)) : D≤Real.sqrt M := by
  have hMpos:0<M:=lt_of_lt_of_le (by positivity) hM
  have hlog:=Real.log_le_log (by positivity : 0<(2:ℝ)^(2^(1024*k^8):ℕ)) hM
  rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat] at hlog
  have hlogD:=Real.log_le_log hD hDb
  rw [Real.log_pow] at hlogD
  have hk7:10≤k^7:=(by norm_num:10≤2^7).trans (Nat.pow_le_pow_left (by omega) _)
  have hke:10*k≤k^8:=by nlinarith [show k^7*k=k^8 by ring]
  have hk10:k^10≤2^(k^8):=by
    calc
      _ ≤ (2^k)^10:=Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^(k*10):=by rw [←pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk8:0<k^8:=by positivity
  have he:2*k^10≤2^(1024*k^8):=by
    calc
      _ ≤ 2*2^(k^8):=Nat.mul_le_mul_left _ hk10
      _ = 2^(k^8+1):=by rw [pow_succ];ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have heR:(2:ℝ)*(k^10:ℕ)≤(2:ℝ)^(1024*k^8):=by exact_mod_cast he
  have hm:=mul_le_mul_of_nonneg_right heR (Real.log_pos (by norm_num:1<(2:ℝ))).le
  rw [Real.sqrt_eq_rpow]
  apply Real.le_rpow_of_log_le hMpos
  nlinarith only [hlog,hlogD,hm]

theorem compact_peng_shortening (x:ℝ) (hx:0<x) (hlog:16≤Real.log x) :
    Real.sqrt x≤x*Real.exp (-2*(Real.log x)^(1/50:ℝ)) := by
  have hv0:0≤Real.log x:=by linarith
  have hr:4≤Real.sqrt (Real.log x):=by have he:=Real.sqrt_le_sqrt hlog;norm_num at he;exact he
  have hs:(Real.log x)^(1/50:ℝ)≤Real.sqrt (Real.log x):=by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hP:=mul_nonneg (Real.sqrt_nonneg (Real.log x)) (show 0≤Real.sqrt (Real.log x)-4 by linarith)
  have hb:2*(Real.log x)^(1/50:ℝ)≤Real.log x/2:=by nlinarith only [hP,hs,Real.sq_sqrt hv0]
  calc
    Real.sqrt x = Real.exp (Real.log x / 2) := by rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx]; congr 1; ring
    _ ≤ Real.exp (Real.log x + (-2*(Real.log x)^(1/50:ℝ))) := Real.exp_le_exp.mpr (by linarith only [hb])
    _ = _ := by rw [Real.exp_add,Real.exp_log hx]

/-- The actual inner endpoint after shortening stays above the
quarter of the new maximum threshold. -/
theorem compact_peng_retained_scale (k:ℕ) (M D S x y:ℝ) (hk:26≤k)
    (hM:(2:ℝ)^(2^(1024*k^8):ℕ)≤M)
    (hD:0<D) (hDb:D≤(2:ℝ)^(k^10)) (hS:1≤S)
    (hx:S*M/D≤x) (hy:x*Real.exp (-2*(Real.log x)^(1/50:ℝ))≤y):
    ((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤y := by
  let T:ℝ:=(2:ℝ)^(2^(1024*k^8):ℕ)
  have hT:0<T:=by positivity
  have hT1:1≤T:=one_le_pow₀ (by norm_num)
  have hM0:0≤M:=hT.le.trans hM
  have hDS:=compact_peng_modulus_sqrt k M D hk hM hD hDb
  have hscale:Real.sqrt M≤S*M/D:=by
    apply (le_div_iff₀ hD).2
    have he:=mul_le_mul_of_nonneg_right hDS (Real.sqrt_nonneg M)
    rw [Real.mul_self_sqrt hM0] at he
    exact (by linarith only [he] : Real.sqrt M*D≤M).trans (le_mul_of_one_le_left hM0 hS)
  have hh:T^(1/2:ℝ)≤x:=by
    apply le_trans _ (hscale.trans hx)
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow hT.le hM (by norm_num)
  have hq:T^(1/4:ℝ)≤x:=(Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)).trans hh
  have hlog:=compact_peng_log_ge_thousand k x (by omega) hq
  have hlog16:16≤Real.log x:=(by norm_num: (16:ℝ)≤2^4).trans ((pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by norm_num:4≤1000)).trans hlog)
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hq
  have hX:T^(1/4:ℝ)≤Real.sqrt x:=by
    rw [Real.sqrt_eq_rpow,show (1/4:ℝ)=1/2*(1/2) by norm_num,Real.rpow_mul hT.le]
    exact Real.rpow_le_rpow (by positivity) hh (by norm_num)
  exact hX.trans ((compact_peng_shortening x hx0 hlog16).trans hy)

#print axioms compact_peng_modulus_sqrt
#print axioms compact_peng_shortening
#print axioms compact_peng_retained_scale
end Erdos287.CompactPole
