-- Adapted from Xuyang Peng, Apache 2.0, SieveModelIntegral/Kernel.lean
-- and ClassicalDI/Moments145/Analytic/Model/Laplace.lean.
import CompactPengNormalizedPoleIdentity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
namespace Erdos287.CompactPole
noncomputable section
open Complex MeasureTheory Set Filter
set_option maxHeartbeats 1000000

def compactFrequency (s:ℝ):ℂ := 1+(s:ℂ)*Complex.I
def compactMellinExponential (u s:ℝ):ℂ := Complex.exp (-(compactFrequency s)*(u:ℂ))
theorem compactMellinExponential_norm (u s:ℝ):‖compactMellinExponential u s‖=Real.exp (-u) := by
  rw [compactMellinExponential,Complex.norm_exp]
  congr 1
  simp [compactFrequency,Complex.mul_re,Complex.add_re]
lemma compactMellinExponential_product (u s t : ℝ) :
    compactMellinExponential u s * compactMellinExponential u t =
      Complex.exp (-(compactFrequency s + compactFrequency t) * (u : ℂ)) := by
  rw [compactMellinExponential, compactMellinExponential, ← Complex.exp_add]
  congr 1
  ring

theorem compact_laplace_kernel (s t : ℝ) :
    (∫ u in Ioi (0 : ℝ), compactMellinExponential u s * compactMellinExponential u t) =
      (compactFrequency s + compactFrequency t)⁻¹ := by
  simp_rw [compactMellinExponential_product]
  rw [integral_exp_mul_complex_Ioi (by simp [compactFrequency,Complex.mul_re] : (-(compactFrequency s + compactFrequency t)).re < 0) 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

def compactLaplaceIntegrand (a b : ℝ → ℂ) (u : ℝ) (st : ℝ × ℝ) : ℂ :=
  a st.1 * b st.2 * compactMellinExponential u st.1 * compactMellinExponential u st.2

theorem compactLaplaceIntegrand_integrable {a b : ℝ → ℂ} (ha : Integrable a) (hb : Integrable b) :
    Integrable (Function.uncurry (compactLaplaceIntegrand a b))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) := by
  have hExp : IntegrableOn (fun u : ℝ => Real.exp (-2 * u)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have hmajor := hExp.mul_prod (ha.norm.mul_prod hb.norm)
  apply hmajor.mono'
  · have hmA : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => a x.2.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) :=
      ha.aestronglyMeasurable.comp_fst.comp_snd
    have hmB : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => b x.2.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) :=
      hb.aestronglyMeasurable.comp_snd.comp_snd
    have hc : Continuous (fun x : ℝ × (ℝ × ℝ) =>
        compactMellinExponential x.1 x.2.1 * compactMellinExponential x.1 x.2.2) := by
      unfold compactMellinExponential compactFrequency
      fun_prop
    convert (hmA.mul hmB).mul hc.aestronglyMeasurable using 1
    ext x
    dsimp [Function.uncurry, compactLaplaceIntegrand]
    ring
  · apply Eventually.of_forall
    rintro ⟨u, s, t⟩
    dsimp [Function.uncurry, compactLaplaceIntegrand]
    rw [norm_mul, norm_mul, norm_mul, compactMellinExponential_norm, compactMellinExponential_norm,
      show -2 * u = -u + -u by ring, Real.exp_add]
    exact le_of_eq (by ring)

theorem compact_rational_laplace_identity {a b : ℝ → ℂ} (ha : Integrable a) (hb : Integrable b) :
    (∫ st : ℝ × ℝ, a st.1 * b st.2 / (compactFrequency st.1 + compactFrequency st.2)) =
      ∫ u in Ioi (0 : ℝ),
        (∫ s, a s * compactMellinExponential u s) * (∫ t, b t * compactMellinExponential u t) := by
  have hswap := integral_integral_swap (compactLaplaceIntegrand_integrable ha hb)
  have hinner (st : ℝ × ℝ) :
      (∫ u in Ioi (0 : ℝ), compactLaplaceIntegrand a b u st) =
        a st.1 * b st.2 / (compactFrequency st.1 + compactFrequency st.2) := by
    have heq : (fun u : ℝ => compactLaplaceIntegrand a b u st) =
        fun u => (a st.1 * b st.2) * (compactMellinExponential u st.1 * compactMellinExponential u st.2) := by
      funext u
      unfold compactLaplaceIntegrand
      ring
    rw [heq, integral_const_mul, compact_laplace_kernel]
    rfl
  have houter (u : ℝ) : (∫ st : ℝ × ℝ, compactLaplaceIntegrand a b u st) =
      (∫ s, a s * compactMellinExponential u s) * (∫ t, b t * compactMellinExponential u t) := by
    rw [← integral_prod_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro st
    unfold compactLaplaceIntegrand
    ring
  calc
    _ = ∫ st : ℝ × ℝ, ∫ u in Ioi (0 : ℝ), compactLaplaceIntegrand a b u st := by
      simp_rw [hinner]
    _ = ∫ u in Ioi (0 : ℝ), ∫ st : ℝ × ℝ, compactLaplaceIntegrand a b u st := hswap.symm
    _ = _ := by simp_rw [houter]


#print axioms compact_laplace_kernel
#print axioms compact_rational_laplace_identity
end
end Erdos287.CompactPole
