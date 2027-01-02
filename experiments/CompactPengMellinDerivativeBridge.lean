-- Adapted from Xuyang Peng, Apache 2.0, Model/Derivative.lean.
import CompactPengLaplaceBridge
import Mathlib.Analysis.Calculus.ParametricIntegral
namespace Erdos287.CompactPole
noncomputable section
open Complex MeasureTheory Set Filter Metric
set_option maxHeartbeats 1000000
lemma compactMellinExponential_hasDerivAt (t s : ℝ) :
    HasDerivAt (fun u : ℝ => compactMellinExponential u s)
      (-(compactFrequency s) * compactMellinExponential t s) t := by
  have hid : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      Complex.ofRealCLM.hasDerivAt (x := t)
  have hlin : HasDerivAt (fun u : ℝ => -(compactFrequency s * (u : ℂ))) (-(compactFrequency s)) t := by
    simpa only [mul_one, Pi.neg_apply] using! (hid.const_mul (compactFrequency s)).neg
  simpa only [compactMellinExponential, compactFrequency, mul_comm, neg_mul, mul_neg] using! hlin.cexp


lemma compactInverseIntegrand_hasDerivAt (f:ℝ→ℂ) (t s:ℝ) :
    HasDerivAt (fun u:ℝ=> f s * compactMellinExponential u s)
       (-(f s * compactFrequency s * compactMellinExponential t s)) t := by
  have hd := (compactMellinExponential_hasDerivAt t s).const_mul (f s)
  simpa only [mul_neg, neg_mul, mul_assoc] using! hd

theorem compact_mellin_integral_hasDerivAt (f:ℝ→ℂ) (hf:Integrable f)
    (hD:Integrable (fun s=>f s*compactFrequency s)) (t₀:ℝ) :
    HasDerivAt (fun t:ℝ=>∫ s,f s*compactMellinExponential t s)
      (∫ s,-(f s*compactFrequency s*compactMellinExponential t₀ s)) t₀ := by
  have hbound : Integrable (fun s=>Real.exp (1-t₀)*‖f s*compactFrequency s‖):=hD.norm.const_mul _
  have hi (t:ℝ):Integrable (fun s=>f s*compactMellinExponential t s):=by
    apply (hf.norm.const_mul (Real.exp (-t))).mono'
    · exact hf.aestronglyMeasurable.mul (by unfold compactMellinExponential compactFrequency;fun_prop)
    · exact Eventually.of_forall fun s=>by rw [norm_mul,compactMellinExponential_norm];ring_nf;exact le_rfl
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t s=>f s*compactMellinExponential t s)
    (F' := fun t s=>-(f s*compactFrequency s*compactMellinExponential t s))
    (s:=ball t₀ 1) (bound:=fun s=>Real.exp (1-t₀)*‖f s*compactFrequency s‖)
    (ball_mem_nhds t₀ (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun t=>(hi t).aestronglyMeasurable) (hi t₀)
    ((hD.aestronglyMeasurable.mul (by unfold compactMellinExponential compactFrequency; fun_prop)).neg)
    (Eventually.of_forall fun s t ht=>by
      rw [norm_neg,norm_mul,compactMellinExponential_norm]
      have hdist:|t-t₀|<1:=by simpa only [mem_ball,Real.dist_eq] using ht
      have hneg:-t≤1-t₀:=by have :=(abs_lt.mp hdist).1;linarith
      have he:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (norm_nonneg (f s*compactFrequency s))
      simpa only [mul_comm] using he)
    hbound (Eventually.of_forall fun s t _=>compactInverseIntegrand_hasDerivAt f t s)
  exact h.2

/-- Any inverse primitive with a known derivative yields its exact weighted Mellin inversion. -/
theorem compact_weighted_mellin_inverse (f:ℝ→ℂ) (P:ℝ→ℂ) (t:ℝ) (d:ℂ)
    (hf:Integrable f) (hD:Integrable (fun s=>f s*compactFrequency s))
    (hinv:∀ t,P t=∫ s,f s*compactMellinExponential t s)
    (hd:HasDerivAt P (-d) t) : d=∫ s,f s*compactFrequency s*compactMellinExponential t s := by
  have hI:=compact_mellin_integral_hasDerivAt f hf hD t
  have he:P=(fun t=>∫ s,f s*compactMellinExponential t s):=funext hinv
  rw [←he] at hI
  have hh:=hI.unique hd
  rw [integral_neg] at hh
  exact (neg_injective hh).symm
#print axioms compact_mellin_integral_hasDerivAt
#print axioms compact_weighted_mellin_inverse
end
end Erdos287.CompactPole
