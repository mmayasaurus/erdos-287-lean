import CompactPengPrimitiveCoeff
import CompactPengTensorIntegral
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
/-- Every finite tensor coefficient factors exactly into its one-dimensional
inverse primitives; not just the zero-divisor term. -/
theorem compact_tensor_coefficient {k:ℕ} (a P:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k))
    (d:Fin k→ℕ) (N:ℝ)
    (hI:∀ i j,Integrable (fun s=>a i j s*oneDivisorFactor N (d i) s))
    (hC:∀ i j,(∫ s,a i j s*oneDivisorFactor N (d i) s)=(ArithmeticFunction.moebius (d i):ℂ)*P i j (Real.log (d i)/Real.log N)) :
    (∫ s:Fin k→ℝ,compactTensorDensity k a A s*divisorMellinFactor N d s) =
      ∑ j∈A,∏ i,(ArithmeticFunction.moebius (d i):ℂ)*P i (j i) (Real.log (d i)/Real.log N) :=by
  classical
  unfold compactTensorDensity divisorMellinFactor
  simp_rw [Finset.sum_mul,←Finset.prod_mul_distrib]
  have hi (j:Fin k→Fin k):Integrable (fun s:Fin k→ℝ=>∏ i,a i (j i) (s i)*oneDivisorFactor N (d i) (s i)):=by
    have h:=Integrable.fintype_prod (fun i=>hI i (j i))
    rwa [←volume_pi] at h
  rw [integral_finsetSum A (fun j _=>hi j)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_fintype_prod_volume_eq_prod (fun i:Fin k=>fun s:ℝ=>a i (j i) s*oneDivisorFactor N (d i) s)]
  exact Finset.prod_congr rfl (fun i _=>hC i (j i))
#print axioms compact_tensor_coefficient
end
end Erdos287.CompactPole
