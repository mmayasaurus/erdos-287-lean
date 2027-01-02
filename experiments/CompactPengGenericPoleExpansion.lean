import CompactPengPhysicalGram
import CompactPengNormalizedPoleIdentity
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
/-- The tensor expansion agrees with the original scale-free marked pole integrand,
including the two marked coordinates. This is an algebraic identity before integration. -/
theorem compact_generic_pole_tensor_expansion {k m n:ℕ} (e:(Fin m⊕Fin n)≃Fin k)
    (a:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (z:(Fin k→ℝ)×(Fin k→ℝ)) :
    compactTensorDensity k a A z.1*compactTensorDensity k a A z.2*
      (∏ i:Fin n, compactFrequency (z.1 (e (.inr i)))*compactFrequency (z.2 (e (.inr i)))/
       (compactFrequency (z.1 (e (.inr i)))+compactFrequency (z.2 (e (.inr i))))) =
      ∑ j∈A,∑ l∈A,compactMixedTensor (fun i=>a (e i) (j (e i))) (fun i=>a (e i) (l (e i)))
         (fun i=>z.1 (e i),fun i=>z.2 (e i)) :=by
  classical
  unfold compactTensorDensity
  rw [Finset.sum_mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  unfold compactMixedTensor
  rw [Fintype.prod_sum_type]
  simp only [compactMixedTerm]
  rw [←Finset.prod_mul_distrib]
  have hA : (∏ i:Fin k,a i (j i) (z.1 i)*a i (l i) (z.2 i)) =
    ∏ i:Fin m⊕Fin n,a (e i) (j (e i)) (z.1 (e i))*a (e i) (l (e i)) (z.2 (e i)):=by
      exact (Fintype.prod_equiv e _ _ (fun _=>rfl)).symm
  rw [hA,Fintype.prod_sum_type]
  rw [mul_assoc]
  congr 1
  exact Finset.prod_mul_distrib.symm
#print axioms compact_generic_pole_tensor_expansion
end
end Erdos287.CompactPole
