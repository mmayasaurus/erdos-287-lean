import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators
namespace Erdos287.CompactPole
/-- Continuous probability-space version of the tighter cutoff.
The mean and second-moment bounds can be supplied by the density
integrals. This does not assume finiteness of the sample space. -/
theorem continuous_kernel_tail {Ω ι:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (S:Finset ι) (Y:ι→Ω→ℝ)
    (k h δ ell:ℝ)
    (hk:0<k) (hh:0≤h) (hd:0<δ) (he:0<ell)
    (hcard:(S.card:ℝ)≤k) (hscale:h=(99/100)*δ/(k*ell))
    (hLp:∀ i∈S,MemLp (Y i) 2 μ)
    (hind:Set.Pairwise ↑S (fun i j=>IndepFun (Y i) (Y j) μ))
    (hme:∀ i∈S, μ[Y i]≤ell)
    (hsq:∀ i∈S, μ[(Y i)^2]≤k) :
    μ {ω | (995/1000)*δ < h*(∑ i∈S,Y i ω)} ≤ ENNReal.ofReal (39204/ell^2) := by
  classical
  let Z : Ω→ℝ := ∑ i∈S,Y i
  have hZLp : MemLp Z 2 μ := memLp_finsetSum' S hLp
  have hZmean : μ[Z] ≤ k*ell := by
    have hsum : μ[Z] = ∑ i∈S, μ[Y i] := by
      unfold Z
      simpa only [Finset.sum_apply] using integral_finsetSum S (fun i hi => (hLp i hi).integrable (by norm_num))
    rw [hsum]
    calc
      _ ≤ ∑ _i∈S,ell := Finset.sum_le_sum hme
      _ = (S.card:ℝ)*ell := by simp
      _ ≤ k*ell := mul_le_mul_of_nonneg_right hcard he.le
  have hZvar : variance Z μ ≤ k^2 := by
    unfold Z
    rw [IndepFun.variance_sum hLp hind]
    calc
      _ ≤ ∑ _i∈S,k := Finset.sum_le_sum (fun i hi =>
        (variance_le_expectation_sq (hLp i hi).aestronglyMeasurable).trans (hsq i hi))
      _ = (S.card:ℝ)*k := by simp
      _ ≤ k^2 := by simpa [pow_two] using mul_le_mul_of_nonneg_right hcard hk.le
  let X : Ω→ℝ := fun ω=>h*Z ω
  have hXLp : MemLp X 2 μ := hZLp.const_mul h
  have hmean : μ[X] ≤ (99/100)*δ := by
    unfold X
    rw [integral_const_mul]
    calc
      _ ≤ h*(k*ell) := mul_le_mul_of_nonneg_left hZmean hh
      _ = _ := by rw [hscale]; field_simp
  have hvar : variance X μ ≤ ((99/100)*δ/ell)^2 := by
    unfold X
    rw [variance_const_mul]
    calc
      _ ≤ h^2*k^2 := mul_le_mul_of_nonneg_left hZvar (sq_nonneg _)
      _ = _ := by rw [hscale]; field_simp
  have hC : 0<(5/1000)*δ := by positivity
  have hh' := meas_ge_le_variance_div_sq hXLp hC
  calc
    _ ≤ μ {ω | (5/1000)*δ ≤ |X ω-μ[X]|} := by
      apply measure_mono
      intro ω hω
      change (995/1000)*δ < h*(∑ i∈S,Y i ω) at hω
      have hx : X ω = h*(∑ i∈S,Y i ω) := by simp [X,Z,Finset.sum_apply]
      change (5/1000)*δ ≤ |X ω-μ[X]|
      exact (show (5/1000)*δ≤X ω-μ[X] by linarith).trans (le_abs_self _)
    _ ≤ ENNReal.ofReal (variance X μ / ((5/1000)*δ)^2) := hh'
    _ ≤ ENNReal.ofReal (39204/ell^2) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (((99/100)*δ/ell)^2)/((5/1000)*δ)^2 :=
          div_le_div_of_nonneg_right hvar (sq_nonneg _)
        _ = _ := by field_simp; ring

#print axioms continuous_kernel_tail
end Erdos287.CompactPole
