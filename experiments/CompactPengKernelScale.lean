import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic
open MeasureTheory Set
open scoped BigOperators
namespace Erdos287.CompactPole
/-- Dimensionally correct change of variables for any real
integrand on the finite product Euclidean coordinate space. -/
theorem kernel_integral_scale (m:ℕ) (h:ℝ) (hh:0≤h) (f:(Fin m→ℝ)→ℝ) :
    (∫ x:(Fin m→ℝ),f (fun i=>h⁻¹*x i)) = h^m*(∫ x:(Fin m→ℝ),f x) := by
  have h1 := Measure.integral_comp_inv_smul_of_nonneg (μ:=(volume:Measure (Fin m→ℝ))) f hh
  convert h1 using 1
  · simp [Module.finrank_pi,smul_eq_mul]

/-- Rescaling the r inner integration variables then squaring and
rescaling the m remaining variables contributes h^(m+2r). This
applies directly to I, J and L by taking r=0,1,2. -/
theorem kernel_marginal_scale (m r:ℕ) (h:ℝ) (hh:0≤h)
    (f:(Fin m→ℝ)→(Fin r→ℝ)→ℝ) :
    (∫ x:(Fin m→ℝ), (∫ y:(Fin r→ℝ),f (fun i=>h⁻¹*x i) (fun i=>h⁻¹*y i))^2) =
      h^(m+2*r)*(∫ x:(Fin m→ℝ),(∫ y:(Fin r→ℝ),f x y)^2) := by
  have hinner : ∀ x:(Fin m→ℝ),
      (∫ y:(Fin r→ℝ),f (fun i=>h⁻¹*x i) (fun i=>h⁻¹*y i)) =
        h^r*(∫ y:(Fin r→ℝ),f (fun i=>h⁻¹*x i) y) :=
    fun x=>kernel_integral_scale r h hh (f (fun i=>h⁻¹*x i))
  simp_rw [hinner,mul_pow]
  rw [integral_const_mul, kernel_integral_scale m h hh (fun x=>(∫ y:(Fin r→ℝ),f x y)^2)]
  rw [←mul_assoc,←pow_mul,←pow_add]
  congr 2
  omega

#print axioms kernel_integral_scale
#print axioms kernel_marginal_scale
end Erdos287.CompactPole
