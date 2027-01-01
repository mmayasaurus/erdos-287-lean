import Mathlib.Tactic
namespace Erdos287.CompactPole

/-- Abstract transfer of the rectangular-kernel integral inequalities,
with multiplicative mass loss on the lower side and expansion on the upper.
The analytic construction of those integral bounds remains separate. -/
theorem kernel_ratio_transfer (I J L I0 J0 L0 k T eps eta:ℝ)
    (hI:0<I) (hI0:0<I0) (hk:0<k) (hT:0≤T)
    (heps:0≤eps) (heps1:eps<1) (heta:0≤eta)
    (hIlo:(1-eps)*I0≤I) (hIhi:I≤(1+eps)*I0)
    (hJlo:(1-eps)*J0≤J) (hLhi:L≤(1+eps)*L0)
    (hJ0:k*J0=T*I0) (hL0:L0=(T/k)^2*I0)
    (hlow:(1-eta)*(1+eps)≤1-eps)
    (hhigh:1+eps≤(1+eta)*(1-eps)) :
    (1-eta)*T≤k*J/I ∧ L/I≤(1+eta)*(T/k)^2 := by
  constructor
  · apply (le_div_iff₀ hI).2
    by_cases h:1-eta≤0
    · have hJ0n:0≤J0:=by
        have h:=mul_nonneg hT hI0.le
        rw [←hJ0] at h
        exact nonneg_of_mul_nonneg_right h hk
      have hJn:0≤J:=(mul_nonneg (by linarith) hJ0n).trans hJlo
      exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hT) hI.le).trans (mul_nonneg hk.le hJn)
    · have h1:=mul_le_mul_of_nonneg_left hIhi (mul_nonneg (show 0≤1-eta by linarith) hT)
      have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow hT) hI0.le
      have h3:=mul_le_mul_of_nonneg_left hJlo hk.le
      calc
        (1-eta)*T*I ≤ (1-eta)*T*((1+eps)*I0) := h1
        _ = ((1-eta)*(1+eps))*T*I0 := by ring
        _ ≤ (1-eps)*T*I0 := h2
        _ = k*((1-eps)*J0) := by linear_combination (eps-1)*hJ0
        _ ≤ k*J := h3
  · apply (div_le_iff₀ hI).2
    have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhigh (sq_nonneg (T/k))) hI0.le
    have h2:=mul_le_mul_of_nonneg_left hIlo (mul_nonneg (show 0≤1+eta by linarith) (sq_nonneg (T/k)))
    calc
      L ≤ (1+eps)*L0 := hLhi
      _ = (1+eps)*(T/k)^2*I0 := by rw [hL0]; ring
      _ ≤ (1+eta)*(1-eps)*(T/k)^2*I0 := h1
      _ = (1+eta)*(T/k)^2*((1-eps)*I0) := by ring
      _ ≤ (1+eta)*(T/k)^2*I := h2

theorem kernel_ratio_slack_example :
    (1-(1/10000000:ℝ))*(1+1/1000000000)≤1-1/1000000000 ∧
    (1+1/1000000000:ℝ)≤(1+1/10000000)*(1-1/1000000000) := by norm_num

#print axioms kernel_ratio_transfer
#print axioms kernel_ratio_slack_example
end Erdos287.CompactPole
