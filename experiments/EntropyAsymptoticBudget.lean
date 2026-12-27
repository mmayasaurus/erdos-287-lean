import EntropyThresholdPowerTransfer
open Filter Asymptotics
open scoped Topology BigOperators
namespace Erdos287
/-- The polylogarithmic inverse-height estimate can be expressed
exactly at integer powers of an integer prime threshold. -/
theorem eventually_power_inverse_height (k:ℕ) (hk:0<k):
    ∃ N:ℕ,∀ P≥N, (inverseEntropy (P^k):ℝ)≤((k:ℝ)+1)^2*(Real.log (P:ℝ)/Real.log 2)^2 := by
  obtain ⟨R,hR⟩:=inverse_entropy_polylog_bound
  have hlog:Tendsto (fun P:ℕ=>Real.log (P:ℝ)/Real.log 2) atTop atTop:=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (Real.log_pos (by norm_num))
  have he:∀ᶠ P:ℕ in atTop, (max (R:ℝ) 1)≤Real.log (P:ℝ)/Real.log 2 ∧ 2≤P:=by
    filter_upwards [hlog.eventually_ge_atTop (max (R:ℝ) 1),eventually_ge_atTop (2:ℕ)] with P h1 h2
    exact ⟨h1,h2⟩
  rw [eventually_atTop] at he
  obtain ⟨N,hN⟩:=he
  refine ⟨N,?_⟩
  intro P hP
  obtain ⟨hr, hP2⟩:=hN P hP
  let x:=Real.log (P:ℝ)/Real.log 2
  let r:=⌈(k:ℝ)*x⌉₊
  have hx1:1≤x:=(le_max_right _ _).trans hr
  have hkR:1≤(k:ℝ):=by exact_mod_cast hk
  have hrR:(k:ℝ)*x≤r:=Nat.le_ceil _
  have hRr:R≤r:=by
    have hRx:(R:ℝ)≤x:=(le_max_left _ _).trans hr
    have hh:x≤(k:ℝ)*x:=by nlinarith [mul_nonneg (show 0≤(k:ℝ)-1 by linarith) (show 0≤x by linarith)]
    exact_mod_cast hRx.trans (hh.trans hrR)
  have hP0:(0:ℝ)<P:=by exact_mod_cast (show 0<P by omega)
  have hl2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hxdef: x*Real.log 2=Real.log P:=by dsimp [x];field_simp
  have hpowR:(P:ℝ)^k≤(2:ℝ)^r:=by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right hrR hl2.le]
  have hpow:P^k≤2^r:=by exact_mod_cast hpowR
  have hhi:=hR r hRr (P^k) hpow
  have hrub:(r:ℝ)<(k:ℝ)*x+1:=Nat.ceil_lt_add_one (by positivity)
  have hrr:(r:ℝ)≤((k:ℝ)+1)*x:=by nlinarith
  have hsq:((r:ℝ)^2)≤((k:ℝ)+1)^2*x^2:=by
    rw [←mul_pow]; exact pow_le_pow_left₀ (by positivity) hrr _
  exact (by exact_mod_cast hhi : (inverseEntropy (P^k):ℝ)≤(r:ℝ)^2).trans hsq

/-- Pure asymptotic absorption of any fixed polylogarithmic
overhead into a strict power saving. The entire contact budget
with a sixth-degree logarithmic loss is eventually smaller than
P^(1-eta/2). -/
theorem eventually_polylog_power_absorb (C η:ℝ) (hC:0≤C) (hη:0<η) :
    ∃ N:ℕ,∀ P≥N, C*(Real.log (P:ℝ))^6*(P:ℝ)^(1-η)≤(P:ℝ)^(1-η/2) := by
  have hsmall:∀ᶠ x:ℝ in atTop,C*(Real.log x)^6≤x^(η/2):=by
    have hh:= (isLittleO_log_rpow_rpow_atTop (6:ℝ) (show 0<η/2 by linarith)).const_mul_left C
    have h:=hh.bound (by norm_num:(0:ℝ)<1)
    filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hx hx1
    rw [one_mul,Real.norm_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (Real.log_nonneg hx1.le) _)),Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    simpa using hx
  have he:∀ᶠ P:ℕ in atTop, C*(Real.log (P:ℝ))^6≤(P:ℝ)^(η/2) ∧ 2≤P:=by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,eventually_ge_atTop (2:ℕ)] with P h1 h2
    exact ⟨h1,h2⟩
  rw [eventually_atTop] at he
  obtain ⟨N,hN⟩:=he
  refine ⟨N,?_⟩
  intro P hP
  obtain ⟨h1,h2⟩:=hN P hP
  have hh:0<(P:ℝ):=by exact_mod_cast (show 0<P by omega)
  calc
    _≤(P:ℝ)^(η/2)*(P:ℝ)^(1-η):=mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hh.le _)
    _=(P:ℝ)^(η/2+(1-η)):=(Real.rpow_add hh _ _).symm
    _=_:=by congr 1;ring
#print axioms eventually_power_inverse_height
#print axioms eventually_polylog_power_absorb
end Erdos287
