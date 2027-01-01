import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos287.CompactPole
/-- Product of finite, integrable real densities equals the joint
density on the product base measure. -/
theorem pi_with_real_density {ι:Type*} [Fintype ι]
    (μ:ι→Measure ℝ) [∀ i,SigmaFinite (μ i)]
    (f:ι→ℝ→ℝ) (hf:∀ i,Integrable (f i) (μ i))
    (hn:∀ i x,0≤f i x) :
    Measure.pi (fun i=>(μ i).withDensity (fun x=>ENNReal.ofReal (f i x))) =
      (Measure.pi μ).withDensity (fun x=>ENNReal.ofReal (∏ i,f i (x i))) := by
  classical
  letI (i:ι) : IsFiniteMeasure ((μ i).withDensity (fun x=>ENNReal.ofReal (f i x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal (hf i) (Filter.Eventually.of_forall (hn i))]
    exact ENNReal.ofReal_lt_top
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi]
  simp_rw [withDensity_apply _ (hs _)]
  have hfi : Integrable (fun ω:ι→ℝ=>∏ i,f i (ω i)) (Measure.pi (fun i=>(μ i).restrict (s i))) :=
    Integrable.fintype_prod (fun i=>(hf i).restrict)
  rw [←ofReal_integral_eq_lintegral_ofReal hfi
      (Filter.Eventually.of_forall (fun ω=>Finset.prod_nonneg (fun i _=>hn i (ω i)))),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _=>integral_nonneg (hn i))]
  apply Finset.prod_congr rfl
  intro i hi
  exact ofReal_integral_eq_lintegral_ofReal (hf i).restrict (Filter.Eventually.of_forall (hn i))

#print axioms pi_with_real_density
end Erdos287.CompactPole
