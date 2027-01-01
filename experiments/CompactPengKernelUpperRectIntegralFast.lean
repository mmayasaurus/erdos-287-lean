import CompactPengKernelTensorUpper
import Mathlib.Tactic
open MeasureTheory Set
open scoped BigOperators Interval ENNReal
namespace Erdos287.CompactPole
theorem upper_rectangle_integral_fast (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1) :
    (∫ x:(Fin m→ℝ),(upperMarginal m r n u h δ x)^2*(∏ i:Fin m,(x i)^(-2:ℤ))
      ∂Measure.pi (fun _:Fin m=>volume.restrict (Ioc (1:ℝ) (n+2:ℝ)))) ≤
        (Real.log (n+2:ℝ))^(2*r)*(1-(n+2:ℝ)⁻¹)^m := by
  let k:ℝ := n+2
  have hk:1<k:=by dsimp [k];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hk0:0<k:=by linarith
  have he:0<Real.log k:=Real.log_pos hk
  have hi:k⁻¹<1:=(inv_lt_one₀ hk0).2 hk
  have ha:0<1-k⁻¹:=by linarith
  letI : IsProbabilityMeasure (kernelLaw k) := kernelLaw_probability k hk
  let ν : Measure (Fin m→ℝ) := Measure.pi (fun _:Fin m=>kernelLaw k)
  let F := upperMarginal m r n u h δ
  have hF:Measurable F:=upperMarginal_measurable _ _ _ _ _ _ hu
  have hInt:Integrable (fun x=>F x^2) ν := by
    apply (memLp_of_bounded (a:=0) (b:=(Real.log k)^(2*r)) _ (hF.pow_const _).aestronglyMeasurable 1).integrable
    · norm_num
    · apply Filter.Eventually.of_forall
      intro x
      have hB:=upperMarginal_bounds m r n u h δ hu h0 h1 x
      refine ⟨sq_nonneg _,?_⟩
      rw [Nat.mul_comm 2 r,pow_mul]
      exact pow_le_pow_left₀ hB.1 hB.2 _
  have hR: (∫ x,F x^2 ∂ν)≤(Real.log k)^(2*r) := by
    calc
      _ ≤ ∫ _x:(Fin m→ℝ),(Real.log k)^(2*r) ∂ν := by
        apply integral_mono hInt (integrable_const _)
        intro x
        have hB:=upperMarginal_bounds m r n u h δ hu h0 h1 x
        rw [Nat.mul_comm 2 r,pow_mul]
        exact pow_le_pow_left₀ hB.1 hB.2 _
      _ = _ := by simp
  unfold ν at hR
  rw [kernel_pi_integral_transfer m k hk] at hR
  have hS := mul_le_mul_of_nonneg_right hR (pow_nonneg ha.le m)
  have hcancel : ((1-k⁻¹)⁻¹)^m * (1-k⁻¹)^m=1 := by
    rw [←mul_pow,inv_mul_cancel₀ ha.ne',one_pow]
  rw [mul_comm (((1-k⁻¹)⁻¹)^m) _] at hS
  simp only [mul_assoc, hcancel, mul_one] at hS
  simpa [k,F] using hS
#print axioms upper_rectangle_integral_fast
end Erdos287.CompactPole
