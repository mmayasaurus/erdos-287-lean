import GrowingLogProtectedMass
open Filter Asymptotics Real
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- The uniform upper error allowance, lower error allowance,
and approximation error are all negligible against the scale.
Bounds are stated in terms of an arbitrary positive margin. -/
theorem eventually_growing_mass_margin (c:ℝ) (hc:0<c) :
    ∀ᶠ r:ℕ in atTop,∀ M:ℕ,2^(4*r)≤M→M<2^(4*(r+1))→
      ∀ a:ℕ,c*(M:ℝ)≤a→
      let A:=4*r^3
      let K:=max ((64*A*r)^2) (16*A*2^r)
      let J:=r*Nat.log 2 M
      ((r*K+J:ℕ):ℝ)/a<c ∧
      ((3*(r*K+(2*J+1)*r^2*J):ℕ):ℝ)/a+4/(a:ℝ)<c ∧
      ((J+1:ℕ):ℝ)/a<c := by
  have hpow : Tendsto (fun r:ℕ=>(2:ℝ)^r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_sieved_rate_budget,eventually_poly_le_pow_two 6 500,
    eventually_gt_atTop (0:ℕ),hpow.eventually_gt_atTop (100/(c*c)+100)] with r hb hpoly hr hlarge
  intro M hm hmu a ha A K J
  have hm0:0<M:=(show 0<(2:ℕ)^(4*r) by positivity).trans_le hm
  have hlog:Nat.log 2 M<4*(r+1):=by
    by_contra! h
    exact (not_le_of_gt hmu) ((Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_log_le_self 2 hm0.ne'))
  have hJ:J≤8*r^2:=by
    dsimp [J]
    have ht:=Nat.mul_le_mul_left r hlog.le
    nlinarith [Nat.mul_le_mul_left r (show 1≤r by omega)]
  have ht: (2:ℕ)^r>0:=by positivity
  have hR:1≤r^2:=Nat.one_le_pow _ _ hr
  have hJ2: (2*J+1)*r^2*J≤136*r^6:=by
    calc
      _≤(2*(8*r^2)+1)*r^2*(8*r^2):=by gcongr
      _≤(17*r^2)*r^2*(8*r^2):=by gcongr;omega
      _=_:=by ring
  have hsmall: (2*J+1)*r^2*J≤2^r:=hJ2.trans (by
    apply le_trans _ hpoly
    gcongr
    norm_num)
  have hJle:J≤2^r:=by
    apply le_trans hJ
    apply le_trans _ hpoly
    have hR':r^2≤r^6:=Nat.pow_le_pow_right hr (by decide)
    nlinarith
  have hK:r*K≤2^(2*r):=hb.2
  have hpow2:2^r≤2^(2*r):=Nat.pow_le_pow_right (by decide) (by omega)
  have hbase:(2:ℝ)^(2*r)=(2^r)^2:=by rw [Nat.mul_comm,pow_mul]
  have hM4:(2:ℝ)^(4*r)≤M:=by exact_mod_cast hm
  have hM4':(2:ℝ)^(4*r)=((2:ℝ)^r)^4:=by rw [Nat.mul_comm,pow_mul]
  have ha0:0<(a:ℝ):=by
    rw [hM4'] at hM4
    have hM0:0<(M:ℝ):=lt_of_lt_of_le (by positivity) hM4
    exact (mul_pos hc hM0).trans_le ha
  have hD: (10:ℝ)*((2:ℝ)^r)^2<c*a:=by
    let X:ℝ:=(2:ℝ)^r
    have hX:1<X:=by nlinarith [show 0≤100/(c*c) by positivity]
    have hcx:100<c*c*X:=by
      have hh:100/(c*c)<X:=by dsimp [X];linarith
      exact (div_lt_iff₀ (by positivity : 0<c*c)).mp hh |>.trans_eq (by ring)
    have hX2:100<c*c*X^2:=by nlinarith [mul_le_mul_of_nonneg_left hX.le (show 0≤c*c*X by positivity)]
    have ha':c*X^4≤a:=by rw [hM4'] at hM4;exact (mul_le_mul_of_nonneg_left hM4 hc.le).trans ha
    have hh:=mul_le_mul_of_nonneg_left ha' hc.le
    have hh2:=mul_lt_mul_of_pos_right hX2 (show 0<X^2 by positivity)
    dsimp [X] at *
    nlinarith
  have hkR:((r*K:ℕ):ℝ)≤((2:ℝ)^r)^2:=by rw [←hbase];exact_mod_cast hK
  have hjR:(J:ℝ)≤((2:ℝ)^r)^2:=by rw [←hbase];exact_mod_cast hJle.trans hpow2
  have hsR:(((2*J+1)*r^2*J:ℕ):ℝ)≤((2:ℝ)^r)^2:=by rw [←hbase];exact_mod_cast hsmall.trans hpow2
  have h1:1≤((2:ℝ)^r)^2:=one_le_pow₀ (one_le_pow₀ (by norm_num))
  push_cast at hkR hsR
  refine ⟨?_,?_,?_⟩
  · apply (div_lt_iff₀ ha0).mpr
    push_cast
    linarith
  · rw [←add_div]
    apply (div_lt_iff₀ ha0).mpr
    push_cast
    linarith
  · apply (div_lt_iff₀ ha0).mpr
    push_cast
    linarith
#print axioms eventually_growing_mass_margin
end Erdos287
