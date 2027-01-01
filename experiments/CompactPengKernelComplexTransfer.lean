import CompactPengKernelPrimitiveActualBound
import CompactPengKernelFourierEnvelope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic
open MeasureTheory Set
open scoped FourierTransform
namespace Erdos287.CompactPole

theorem kernel_ofReal_iterated (f:ℝ→ℝ) (n:ℕ) (hf:ContDiff ℝ n f) :
    iteratedDeriv n (fun t=>((f t:ℝ):ℂ))=fun t=>((iteratedDeriv n f t:ℝ):ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn:ContDiff ℝ n f:=hf.of_le (by exact_mod_cast Nat.le_succ n)
    rw [iteratedDeriv_succ,ih hn,iteratedDeriv_succ]
    funext t
    have hd:DifferentiableAt ℝ (iteratedDeriv n f) t:=
      hf.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n) t
    have he:HasDerivAt (fun x=>((iteratedDeriv n f x:ℝ):ℂ)) ((deriv (iteratedDeriv n f) t:ℝ):ℂ) t:=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    exact he.deriv

theorem kernel_real_compact_fourier (f:ℝ→ℝ) (n:ℕ) (u D:ℝ)
    (hf:ContDiff ℝ n f) (hs:tsupport f⊆Set.Icc (-1) 1)
    (hD:0≤D)
    (hA:∀ t∈Set.Icc (-1:ℝ) 1, |f t|≤D)
    (hB:∀ t∈Set.Icc (-1:ℝ) 1, |iteratedDeriv n f t|≤D) :
    (1+|u|)^n*‖𝓕 (fun t=>((f t:ℝ):ℂ)) u‖≤4*2^n*D := by
  refine kernel_fourier_envelope (fun t=>((f t:ℝ):ℂ)) n u D (Complex.ofRealCLM.contDiff.comp hf) ?_ hD ?_ ?_
  · apply closure_minimal _ isClosed_Icc
    intro t ht
    apply hs
    apply subset_closure
    intro hZ
    apply ht
    simpa [hZ]
  · intro t ht
    simpa [Complex.norm_real,Real.norm_eq_abs] using hA t ht
  · intro t ht
    rw [kernel_ofReal_iterated f n hf]
    simpa [Complex.norm_real,Real.norm_eq_abs] using hB t ht

#print axioms kernel_ofReal_iterated
#print axioms kernel_real_compact_fourier
end Erdos287.CompactPole
