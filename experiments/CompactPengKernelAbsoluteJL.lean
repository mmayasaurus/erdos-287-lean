import CompactPengKernelAbsoluteLower
import Mathlib.Tactic
namespace Erdos287.CompactPole

/-- Uniform absolute bound for all three moments of the tightened kernel,
using the same retained rectangle and the exact coordinate scaling. -/
theorem kernel_abs_rect_lower (k h ell a:ℝ) (m r N:ℕ)
    (hk:2≤k) (ha:(k^2)⁻¹<h*a) (he:(k^2)⁻¹<h*ell)
    (hN:m+r=N) (hr:r+1≤N) :
    ((k^N)⁻¹)^4 < (1-1/10^9)*(h*a)^m*(h*ell)^(2*r) := by
  have hk0:0<k:=by linarith
  have hy:0<(k^2)⁻¹:=by positivity
  have hY:(k^2)⁻¹≤1/4:=by
    rw [←one_div]
    apply (div_le_div_iff₀ (sq_pos_of_pos hk0) (by norm_num : 0<(4:ℝ))).2
    nlinarith
  have hY1:(k^2)⁻¹≤1:=by linarith
  have hP:((k^2)⁻¹)^m≤(h*a)^m:=pow_le_pow_left₀ hy.le ha.le _
  have hQ:((k^2)⁻¹)^(2*r)≤(h*ell)^(2*r):=pow_le_pow_left₀ hy.le he.le _
  have hR:((k^2)⁻¹)^(2*N-(m+2*r))≤1/4:=by
    calc
      _ ≤ ((k^2)⁻¹)^1 := pow_le_pow_of_le_one hy.le hY1 (by omega)
      _ ≤ _ := by simpa using hY
  have hB:0<((k^2)⁻¹)^(m+2*r):=by positivity
  calc
    _ = ((k^2)⁻¹)^(2*N) := by
      simp only [←inv_pow,←pow_mul]
      rw [show N*4=2*(2*N) by omega]
    _ = ((k^2)⁻¹)^(2*N-(m+2*r)) * ((k^2)⁻¹)^(m+2*r) := by
      rw [←pow_add,show 2*N-(m+2*r)+(m+2*r)=2*N by omega]
    _ ≤ (1/4)*((k^2)⁻¹)^(m+2*r) := mul_le_mul_of_nonneg_right hR hB.le
    _ < (1-1/10^9)*((k^2)⁻¹)^(m+2*r) := by
      exact mul_lt_mul_of_pos_right (by norm_num) hB
    _ = (1-1/10^9)*(((k^2)⁻¹)^m*((k^2)⁻¹)^(2*r)) := by rw [pow_add]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hP hQ (pow_nonneg hy.le _) (pow_nonneg (hy.le.trans ha.le) _)

theorem tightened_abs_all (m r n:ℕ) (u:ℝ→ℝ) (δ:ℝ)
    (hk:10^20≤(n+1:ℝ)) (hd:1/1000000≤δ)
    (hl:8000000<Real.log (n+1:ℝ)) (hr:r≤2) (hm:m+r=n+1)
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hu0:∀ t≤0,u t=1) (hu1:∀ t≥1,u t=0) :
    (((n+1:ℝ)^(n+1))⁻¹)^4 <
      scaledMoment m r n u ((99/100)*δ/((n+1:ℝ)*Real.log (n+1:ℝ))) δ := by
  let k:ℝ := n+1
  let h:ℝ := (99/100)*δ/(k*Real.log k)
  have hk':10^12≤k:=by dsimp [k];linarith
  have hp:0<δ:=by linarith
  have hk0:0<k:=by linarith
  have hlog:0<Real.log k:=by linarith [hl]
  have hpos:0<h:=by positivity
  have hi:0<k⁻¹:=by positivity
  have hL:=kernel_log_scale_bound k hk
  have hH:=kernel_scale_gt_inv_sq k δ hk' (by linarith [hl]) hd hL
  have hE:(k^2)⁻¹<h*Real.log k:= hH.trans (mul_lt_mul_of_pos_left (by linarith [hl]) hpos)
  have hn:3≤n:=by
    by_contra! h
    have hh:(n:ℝ)<3:=by exact_mod_cast h
    linarith
  have hA:=kernel_abs_rect_lower k h (Real.log k) (1-k⁻¹) m r (n+1) (by linarith) hH hE hm (by omega)
  have hB:=scaled_moment_bounds m r n u δ hk' hr (by omega) hp hl hu h0 h1 hu0 hu1
  change ((k^(n+1))⁻¹)^4<scaledMoment m r n u h δ
  apply hA.trans_le
  have heq:(1-1/10^9)*(h*(1-k⁻¹))^m*(h*Real.log k)^(2*r)=
      (1-1/10^9)*scaledRect m r n h := by
    unfold scaledRect rectMoment
    rw [mul_pow,mul_pow,pow_add]
    ring
  rw [heq]
  exact hB.1

#print axioms kernel_abs_rect_lower
#print axioms tightened_abs_all
end Erdos287.CompactPole
