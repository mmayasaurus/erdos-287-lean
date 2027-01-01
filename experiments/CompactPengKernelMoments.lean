import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
open MeasureTheory Set
open scoped Interval
namespace Erdos287.CompactPole

private theorem zero_not_range (k:ℝ) (hk:1<k) : (0:ℝ) ∉ [[1,k]] := by
  rw [Set.uIcc_of_le hk.le]
  simp

theorem kernel_density_integral (k:ℝ) (hk:1<k) :
    (∫ x in (1:ℝ)..k, x^(-2:ℤ)) = 1-k⁻¹ := by
  rw [integral_zpow (Or.inr ⟨by norm_num,zero_not_range k hk⟩)]
  norm_num [zpow_neg]
  <;> ring

theorem kernel_first_moment_integral (k:ℝ) (hk:1<k) :
    (∫ x in (1:ℝ)..k, (x-1)*x^(-2:ℤ)) = Real.log k-(1-k⁻¹) := by
  have h₀ := zero_not_range k hk
  have h1 : IntervalIntegrable (fun x:ℝ=>x⁻¹) volume 1 k := by
    simpa using (intervalIntegral.intervalIntegrable_zpow (n:=(-1:ℤ)) (Or.inr h₀) :
      IntervalIntegrable (fun x:ℝ=>x^(-1:ℤ)) volume 1 k)
  have h2 : IntervalIntegrable (fun x:ℝ=>x^(-2:ℤ)) volume 1 k :=
    intervalIntegral.intervalIntegrable_zpow (Or.inr h₀)
  calc
    _ = ∫ x in (1:ℝ)..k, x⁻¹-x^(-2:ℤ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx0 : x≠0 := fun h=>h₀ (h ▸ hx)
      dsimp
      rw [zpow_neg]
      norm_num
      field_simp
      <;> ring
    _ = _ := by
      rw [intervalIntegral.integral_sub h1 h2, integral_inv h₀, kernel_density_integral k hk]
      simp

theorem kernel_second_moment_integral (k:ℝ) (hk:1<k) :
    (∫ x in (1:ℝ)..k, (x-1)^2*x^(-2:ℤ)) = k-2*Real.log k-k⁻¹ := by
  have h₀ := zero_not_range k hk
  have h1 : IntervalIntegrable (fun x:ℝ=>x⁻¹) volume 1 k := by
    simpa using (intervalIntegral.intervalIntegrable_zpow (n:=(-1:ℤ)) (Or.inr h₀) :
      IntervalIntegrable (fun x:ℝ=>x^(-1:ℤ)) volume 1 k)
  have h2 : IntervalIntegrable (fun x:ℝ=>x^(-2:ℤ)) volume 1 k :=
    intervalIntegral.intervalIntegrable_zpow (Or.inr h₀)
  have hc : IntervalIntegrable (fun _:ℝ => (1:ℝ)) volume 1 k := intervalIntegrable_const
  have h1' : IntervalIntegrable (fun x:ℝ=>2*x⁻¹) volume 1 k := h1.const_mul 2
  calc
    _ = ∫ x in (1:ℝ)..k, (1-2*x⁻¹)+x^(-2:ℤ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx0 : x≠0 := fun h=>h₀ (h ▸ hx)
      dsimp
      rw [zpow_neg]
      norm_num
      field_simp
      <;> ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hc.sub h1') h2,
        intervalIntegral.integral_sub hc h1', intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_inv h₀, kernel_density_integral k hk]
      simp
      ring

theorem kernel_normalized_first_moment (k:ℝ) (hk:1<k) :
    (∫ x in (1:ℝ)..k, (x-1)*x^(-2:ℤ))/(1-k⁻¹) ≤ Real.log k := by
  rw [kernel_first_moment_integral k hk]
  have hp:0<k:=by linarith
  have hn:0<1-k⁻¹:=by
    have h: k⁻¹<1:=by simpa using (inv_lt_one₀ hp).2 hk
    linarith
  apply (div_le_iff₀ hn).2
  have h := Real.log_le_sub_one_of_pos hp
  have h' : Real.log k*k⁻¹ ≤ (k-1)*k⁻¹ :=
    mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hp.le)
  have hh : k*k⁻¹=1 := mul_inv_cancel₀ hp.ne'
  nlinarith

theorem kernel_normalized_second_moment (k:ℝ) (hk:1<k) :
    (∫ x in (1:ℝ)..k, (x-1)^2*x^(-2:ℤ))/(1-k⁻¹) ≤ k := by
  rw [kernel_second_moment_integral k hk]
  have hp:0<k:=by linarith
  have hki : k⁻¹<1:=by simpa using (inv_lt_one₀ hp).2 hk
  have hn:0<1-k⁻¹:=by linarith
  apply (div_le_iff₀ hn).2
  have h := Real.one_sub_inv_le_log_of_pos hp
  have hh : k*k⁻¹=1 := mul_inv_cancel₀ hp.ne'
  nlinarith

#print axioms kernel_density_integral
#print axioms kernel_first_moment_integral
#print axioms kernel_second_moment_integral
#print axioms kernel_normalized_first_moment
#print axioms kernel_normalized_second_moment
end Erdos287.CompactPole
