import CompactPengKernelScaledMoments
import CompactPengKernelRatioTransfer
import Mathlib.Tactic
open MeasureTheory Set
open scoped BigOperators Interval
namespace Erdos287.CompactPole
noncomputable def scaledMoment (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ) : ℝ :=
  ∫ x:(Fin m→ℝ), (∫ y:(Fin r→ℝ),
    splitKernel m r n u h δ (fun i=>h⁻¹*x i+1) (fun i=>h⁻¹*y i+1))^2

noncomputable def scaledRect (m r n:ℕ) (h:ℝ) : ℝ :=
  h^(m+2*r)*rectMoment m r n

theorem scaled_moment_bounds (m r n:ℕ) (u:ℝ→ℝ) (δ:ℝ)
    (hk:10^12≤(n+1:ℝ)) (hr:r≤2) (hm:m+r≤n+1) (hd:0<δ)
    (hlog:8000000<Real.log (n+1:ℝ))
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hu0:∀ t≤0,u t=1) (hu1:∀ t≥1,u t=0) :
    let h:ℝ := (99/100)*δ/((n+1:ℝ)*Real.log (n+1:ℝ))
    (1-1/10^9)*scaledRect m r n h≤scaledMoment m r n u h δ ∧
      scaledMoment m r n u h δ≤(1+1/10^9)*scaledRect m r n h := by
  let k:ℝ := n+1
  have hk1:1<k:=by dsimp [k];linarith
  have hk0:0<k:=by linarith
  have he:0<Real.log k:=Real.log_pos hk1
  have hi:k⁻¹<1:=(inv_lt_one₀ hk0).2 hk1
  have ha:0<1-k⁻¹:=by linarith
  have hn:0<n:=by by_contra! hc; simp [Nat.eq_zero_of_le_zero hc] at hk;norm_num at hk
  let h:ℝ := (99/100)*δ/(k*Real.log k)
  have hH:0<h:=by positivity
  have hV:(39204:ℝ)/(Real.log k)^2≤1/10^9:=by
    apply (div_le_iff₀ (sq_pos_of_pos he)).2
    have hlog':8000000<Real.log k:=hlog
    nlinarith [sq_nonneg (Real.log k-8000000)]
  have hR:0≤rectMoment m r n:=by
    unfold rectMoment
    exact mul_nonneg (pow_nonneg he.le _) (pow_nonneg ha.le _)
  have hL:=full_moment_lower m r n u δ hn hr hm hd (by linarith) hu h0 h1 hu0 hu1
  have hU:=full_moment_upper m r n u h δ hu h0 h1 hu1 hk (by linarith) (by omega) hr
  change (1-1/10^9)*scaledRect m r n h≤scaledMoment m r n u h δ ∧ _
  unfold scaledRect scaledMoment
  rw [actual_scaled_moment_eq m r n u h δ hH.le]
  constructor
  · have hL':(1-1/10^9)*rectMoment m r n≤fullMoment m r n u h δ :=
      (mul_le_mul_of_nonneg_right (by linarith) hR).trans hL
    have hM:=mul_le_mul_of_nonneg_left hL' (pow_nonneg hH.le (m+2*r))
    linarith [hM]
  · have hM:=mul_le_mul_of_nonneg_left hU (pow_nonneg hH.le (m+2*r))
    linarith [hM]

/-- Full scaled kernel ratio theorem, with the thinner support margin.
I,J,L use the same h, n and cutoff, and m+r=k. -/
theorem tightened_kernel_ratios (n:ℕ) (u:ℝ→ℝ) (δ:ℝ)
    (hk:10^12≤(n+1:ℝ)) (hd:0<δ)
    (hl:8000000<Real.log (n+1:ℝ))
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hu0:∀ t≤0,u t=1) (hu1:∀ t≥1,u t=0) :
    let k:ℝ := n+1
    let h:ℝ := (99/100)*δ/(k*Real.log k)
    let T := k*h*(Real.log k)^2/(1-k⁻¹)
    let I := scaledMoment (n+1) 0 n u h δ
    let J := scaledMoment n 1 n u h δ
    let L := scaledMoment (n-1) 2 n u h δ
    0<I ∧ (1-1/10^7)*T≤k*J/I ∧ L/I≤(1+1/10^7)*(T/k)^2 := by
  let k:ℝ := n+1
  have hk1:1<k:=by dsimp [k];linarith
  have hk0:0<k:=by linarith
  have he:0<Real.log k:=Real.log_pos hk1
  have hi:k⁻¹<1:=(inv_lt_one₀ hk0).2 hk1
  have ha:0<1-k⁻¹:=by linarith
  have hn:0<n:=by by_contra! hc; simp [Nat.eq_zero_of_le_zero hc] at hk;norm_num at hk
  let h:ℝ := (99/100)*δ/(k*Real.log k)
  have hH:0<h:=by positivity
  let T := k*h*(Real.log k)^2/(1-k⁻¹)
  have hT:0≤T:=by positivity
  let I := scaledMoment (n+1) 0 n u h δ
  let J := scaledMoment n 1 n u h δ
  let L := scaledMoment (n-1) 2 n u h δ
  let I0 := scaledRect (n+1) 0 n h
  let J0 := scaledRect n 1 n h
  let L0 := scaledRect (n-1) 2 n h
  have hB0:=scaled_moment_bounds (n+1) 0 n u δ hk (by omega) (by omega) hd hl hu h0 h1 hu0 hu1
  have hB1:=scaled_moment_bounds n 1 n u δ hk (by omega) (by omega) hd hl hu h0 h1 hu0 hu1
  have hB2:=scaled_moment_bounds (n-1) 2 n u δ hk (by omega) (by omega) hd hl hu h0 h1 hu0 hu1
  have hI0 : 0<I0:=by
    unfold I0 scaledRect rectMoment
    exact mul_pos (pow_pos hH _) (mul_pos (pow_pos he _) (pow_pos ha _))
  have hI:0<I:=lt_of_lt_of_le (mul_pos (by norm_num:0<(1-1/10^9:ℝ)) hI0) hB0.1
  have hJ0:k*J0=T*I0:=by
    unfold J0 I0 T scaledRect rectMoment
    have hj:n+2*1=n+1+1:=by omega
    rw [hj,pow_succ,pow_succ (1-k⁻¹) n]
    simp only [Nat.mul_zero,add_zero,pow_zero,one_mul]
    field_simp
    <;> ring
  have hL0:L0=(T/k)^2*I0:=by
    unfold L0 I0 T scaledRect rectMoment
    have hN:(n-1)+4=(n+1)+2:=by omega
    have hA:n+1=(n-1)+2:=by omega
    rw [hN,pow_add,hA]
    simp only [Nat.mul_zero,add_zero,pow_zero,one_mul]
    rw [pow_add (1-k⁻¹) (n-1) 2]
    field_simp
    <;> ring
  refine ⟨hI,?_⟩
  exact kernel_ratio_transfer I J L I0 J0 L0 k T (1/10^9) (1/10^7)
    hI hI0 hk0 hT (by norm_num) (by norm_num) (by norm_num)
    hB0.1 hB0.2 hB1.1 hB2.2 hJ0 hL0 (by norm_num) (by norm_num)

#print axioms scaled_moment_bounds
#print axioms tightened_kernel_ratios
end Erdos287.CompactPole
