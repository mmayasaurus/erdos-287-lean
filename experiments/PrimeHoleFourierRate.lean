import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- The zero-free prime-column fraction tends to zero at the
polynomial column scales used in the repair supply. For any fixed
D the size is eventually below N^5/(D log N). -/
theorem eventual_zero_free_prime_column_fraction (D:ℕ) (hD:0<D):
    ∀ᶠ n:ℕ in atTop, ∀ N:ℕ,
      ((N:ℝ)-1<2*n ∨ (N:ℝ)-1≤56*n ∨ ((N:ℝ)-1)^3≤2048*(n:ℝ)^13)→
      (N:ℝ)≤((n:ℝ)^5)/(D*Real.log (2*(n:ℝ)^5)) := by
  have hlog := isLittleO_log_rpow_rpow_atTop (1:ℝ) (show (0:ℝ)<1/4 by norm_num)
  have hbase:(fun x:ℝ=>Real.log x)=o[atTop](fun x:ℝ=>x^(1/4:ℝ)):=by simpa using hlog
  have hsmall:=hbase.bound (show (0:ℝ)<1/12 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,eventually_ge_atTop (10000000*(D+1)^3:ℕ)] with n hn hN
  intro N hbound
  have hnR:(10000000:ℝ)*(D+1)^3≤n:=by exact_mod_cast hN
  have hDR:0<(D:ℝ):=by exact_mod_cast hD
  have hNpow:0<(10000000:ℝ)*(D+1)^3:=by positivity
  have hn0:0<(n:ℝ):=hNpow.trans_le hnR
  have hn1:(1:ℝ)≤n:=by
    have h:1≤((D:ℝ)+1)^3:=one_le_pow₀ (by linarith)
    nlinarith
  have hn16:(16:ℝ)≤n:=by
    have h:1≤((D:ℝ)+1)^3:=one_le_pow₀ (by linarith)
    nlinarith
  have hln:0≤Real.log (n:ℝ):=Real.log_nonneg hn1
  have hln2:Real.log 2≤Real.log (n:ℝ):=Real.log_le_log (by norm_num) (by linarith)
  rw [Real.norm_of_nonneg hln,Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hn
  have hlw:Real.log (2*(n:ℝ)^5)≤(n:ℝ)^(1/4:ℝ):=by
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hn0.ne'),Real.log_pow]
    linarith
  have hwpos:0<Real.log (2*(n:ℝ)^5):=Real.log_pos (by have h:1≤(n:ℝ)^5:=one_le_pow₀ hn1;linarith)
  have hden:0<(D:ℝ)*Real.log (2*(n:ℝ)^5):=mul_pos hDR hwpos
  have hlarge: (1000000:ℝ)*D^3<n:=by
    have h1:(D:ℝ)^3≤((D:ℝ)+1)^3:=pow_le_pow_left₀ hDR.le (by linarith) 3
    nlinarith
  have hlogcube:Real.log (2*(n:ℝ)^5)^3≤(n:ℝ):=by
    have hh:=pow_le_pow_left₀ hwpos.le hlw 3
    have he:((n:ℝ)^(1/4:ℝ))^3=(n:ℝ)^(3/4:ℝ):=by rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le];norm_num
    rw [he] at hh
    exact hh.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show 3/4≤(1:ℝ) by norm_num))
  have hlogn:Real.log (2*(n:ℝ)^5)≤n:=hlw.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show 1/4≤(1:ℝ) by norm_num))
  have hsmallcard: (57:ℝ)*n<(n:ℝ)^5/((D:ℝ)*Real.log (2*(n:ℝ)^5)):=by
    apply (lt_div_iff₀ hden).2
    have hdle:(D:ℝ)≤n:=by
      have hD1:1≤(D:ℝ):=by exact_mod_cast hD
      have hpow:(D:ℝ)≤(D:ℝ)^3:=by simpa using pow_le_pow_right₀ hD1 (show 1≤3 by decide)
      nlinarith
    have hh:57*(n:ℝ)^3<(n:ℝ)^5:=by
      have hs:57<(n:ℝ)^2:=by nlinarith
      calc
        _<(n:ℝ)^2*(n:ℝ)^3:=mul_lt_mul_of_pos_right hs (by positivity)
        _=_:=by ring
    have h1:=mul_le_mul hdle hlogn hwpos.le hn0.le
    nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0≤57*(n:ℝ) by positivity),hh]
  rcases hbound with h|h|h
  · exact (show (N:ℝ)≤57*n by linarith).trans hsmallcard.le
  · exact (show (N:ℝ)≤57*n by linarith).trans hsmallcard.le
  · by_contra! hbad
    have hC1:1≤(N:ℝ):=by linarith [hsmallcard.trans hbad]
    have hC2:2≤(N:ℝ):=by linarith
    have hhalf:(N:ℝ)/2≤(N:ℝ)-1:=by linarith
    have hcube:=pow_le_pow_left₀ (show 0≤(N:ℝ)/2 by positivity) hhalf 3
    have hcb:(N:ℝ)^3≤16384*(n:ℝ)^13:=by
      nlinarith only [hcube,h]
    have hbad':(n:ℝ)^5<(N:ℝ)*((D:ℝ)*Real.log (2*(n:ℝ)^5)):=(div_lt_iff₀ hden).mp hbad
    have hcube':(n:ℝ)^15<((N:ℝ)*((D:ℝ)*Real.log (2*(n:ℝ)^5)))^3:=by
      rw [show 15=5*3 by decide,pow_mul]
      exact pow_lt_pow_left₀ hbad' (by positivity) (by decide)
    rw [mul_pow,mul_pow] at hcube'
    have hh:=mul_le_mul hcb (mul_le_mul_of_nonneg_left hlogcube (show 0≤(D:ℝ)^3 by positivity)) (by positivity) (by positivity)
    have hfinal:16384*(n:ℝ)^13*((D:ℝ)^3*n)<(n:ℝ)^15:=by
      have hlt:16384*(D:ℝ)^3<n:=by nlinarith
      calc
        _=(16384*(D:ℝ)^3)*(n:ℝ)^14:=by ring
        _<n*(n:ℝ)^14:=mul_lt_mul_of_pos_right hlt (by positivity)
        _=_:=by ring
    exact (not_lt_of_ge ((hh.trans hfinal.le))) hcube'
#print axioms eventual_zero_free_prime_column_fraction
end Erdos287
