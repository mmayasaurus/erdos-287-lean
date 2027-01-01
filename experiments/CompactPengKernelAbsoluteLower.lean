import CompactPengKernelRatioFinish
import Mathlib.Tactic
namespace Erdos287.CompactPole

/-- Elementary bound converting the compared rectangular integrals
into the k^(-4k) lower bound used in Peng's later error estimates.
The scale h and log(k) must meet the displayed size conditions. -/
theorem kernel_abs_I_lower (k:ℝ) (N:ℕ) (h:ℝ)
    (hk:2≤k) (hH:(k^2)⁻¹<h*(1-k⁻¹)) (hN:1≤N) :
    (k^N)⁻¹^4 < (1-1/10^9)*(h*(1-k⁻¹))^N := by
  have hk0:0<k:=by linarith
  have hy:0<(k^2)⁻¹:=by positivity
  have hpow : ((k^2)⁻¹)^N < (h*(1-k⁻¹))^N := pow_lt_pow_left₀ hH hy.le (by omega)
  have hx:(k^N)⁻¹ ≤ (1:ℝ)/2:=by
    rw [←one_div]
    apply (div_le_div_iff₀ (pow_pos hk0 _) (by norm_num : 0<(2:ℝ))).2
    have h2:(2:ℝ)≤k^N := by
      calc
        _ ≤ k := hk
        _ = k^1 := by simp
        _ ≤ _ := pow_le_pow_right₀ (by linarith) hN
    linarith
  have hp:0<(k^N)⁻¹:=by positivity
  have hB:(k^N)⁻¹^2 < 1-1/10^9 := by nlinarith [mul_nonneg hp.le (show 0≤1/2-(k^N)⁻¹ by linarith)]
  calc
    _ = (k^N)⁻¹^2*(k^N)⁻¹^2 := by ring
    _ < (1-1/10^9)*((k^N)⁻¹)^2 := by gcongr
    _ = (1-1/10^9)*((k^2)⁻¹)^N := by
      simp only [←inv_pow,←pow_mul]
      congr 2
      omega
    _ < _ := by gcongr

theorem kernel_scale_gt_inv_sq (k δ:ℝ)
    (hk:10^12≤k) (he:1≤Real.log k)
    (hδ:1/1000000≤δ) (hL:Real.log k≤k/10000000) :
    (k^2)⁻¹ < ((99/100)*δ/(k*Real.log k))*(1-k⁻¹) := by
  have hp:0<k:=by linarith
  have hlp:0<Real.log k:=by linarith
  have hi:k⁻¹<1:=(inv_lt_one₀ hp).2 (by linarith)
  have hI:0<1-k⁻¹:=by linarith
  rw [←one_div,div_mul_eq_mul_div]
  apply (div_lt_div_iff₀ (sq_pos_of_pos hp) (mul_pos hp hlp)).2
  have hEq:k^2*(1-k⁻¹)=k^2-k:=by field_simp <;> ring
  have hX:0≤k^2-k:=by nlinarith
  have h1:=mul_le_mul_of_nonneg_right hδ (show 0≤(99/100)*(k^2-k) by positivity)
  have h2:=mul_le_mul_of_nonneg_left hL hp.le
  calc
    _ ≤ k*(k/10000000) := by simpa using h2
    _ < (99/100)*(1/1000000)*(k^2-k):=by nlinarith
    _ ≤ (99/100)*δ*(k^2-k):=by linarith [h1]
    _ = _ := by rw [←hEq];ring

theorem kernel_log_scale_bound (k:ℝ) (hk:10^20≤k) :
    Real.log k≤k/10000000 := by
  have hp:0<k:=by linarith
  have hS:0<Real.sqrt k:=Real.sqrt_pos_of_pos hp
  have h := Real.log_le_sub_one_of_pos hS
  have hEq:(Real.sqrt k)^2=k := Real.sq_sqrt hp.le
  have hlog:Real.log k=2*Real.log (Real.sqrt k):=by
    have hP:=Real.log_pow (Real.sqrt k) 2
    rw [hEq] at hP
    simpa using hP
  have hmin:2*10000000≤Real.sqrt k:=by
    by_contra! hc
    nlinarith [mul_nonneg (show 0≤2*10000000-Real.sqrt k by linarith) (show 0≤2*10000000+Real.sqrt k by linarith)]
  rw [hlog]
  nlinarith [mul_nonneg (show 0≤Real.sqrt k-2*10000000 by linarith) hS.le]

theorem tightened_abs_I (n:ℕ) (u:ℝ→ℝ) (δ:ℝ)
    (hk:10^20≤(n+1:ℝ)) (hd:1/1000000≤δ)
    (hl:8000000<Real.log (n+1:ℝ))
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hu0:∀ t≤0,u t=1) (hu1:∀ t≥1,u t=0) :
    (((n+1:ℝ)^(n+1))⁻¹)^4 <
      scaledMoment (n+1) 0 n u ((99/100)*δ/((n+1:ℝ)*Real.log (n+1:ℝ))) δ := by
  let k:ℝ := n+1
  let h:ℝ := (99/100)*δ/(k*Real.log k)
  have hk':10^12≤k:=by dsimp [k];linarith
  have hp:0<δ:=by linarith
  have hL:=kernel_log_scale_bound k hk
  have hH:=kernel_scale_gt_inv_sq k δ hk' (by linarith [hl]) hd hL
  have hA:=kernel_abs_I_lower k (n+1) h (by linarith) hH (by omega)
  have hB:=scaled_moment_bounds (n+1) 0 n u δ hk' (by omega) (by omega) hp hl hu h0 h1 hu0 hu1
  change ((k^(n+1))⁻¹)^4<scaledMoment (n+1) 0 n u h δ
  apply hA.trans_le
  have heq:(h*(1-k⁻¹))^(n+1)=scaledRect (n+1) 0 n h := by
    unfold scaledRect rectMoment
    simp [k,mul_pow]
  rw [heq]
  exact hB.1

#print axioms tightened_abs_I
#print axioms kernel_log_scale_bound
#print axioms kernel_scale_gt_inv_sq
#print axioms kernel_abs_I_lower
end Erdos287.CompactPole
