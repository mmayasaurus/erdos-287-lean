-- Finite cross-term expansion adapted from Peng, Model/Gram.lean.
import CompactPengMixedPhysicalTensor
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
/-- Finite families of cells, with any shared index set, preserve exact
Gram evaluation after summing every cross term. -/
theorem compact_mixed_gram {ι:Type*} {m n:ℕ} (A:Finset ι)
    (a P f:ι→(Fin m⊕Fin n)→ℝ→ℂ)
    (hP:∀ j i,P j (.inl i) 0=∫ s,a j (.inl i) s*compactMellinExponential 0 s)
    (ha:∀ j (i:Fin n),Integrable (fun s=>a j (.inr i) s*compactFrequency s))
    (hf:∀ j (i:Fin n) t,0<t→f j (.inr i) t=∫ s,a j (.inr i) s*compactFrequency s*compactMellinExponential t s)
    (hInt:∀ j∈A,∀ l∈A,Integrable (compactMixedTensor (a j) (a l)))
    (hPhys:∀ j∈A,∀ l∈A,Integrable (fun u:Fin n→ℝ=>compactMarginal (P j) (f j) u*compactMarginal (P l) (f l) u)
      (Measure.pi (fun _:Fin n=>volume.restrict (Ioi (0:ℝ))))) :
    (∫ z,∑ j∈A,∑ l∈A,compactMixedTensor (a j) (a l) z)=
      ∫ u:Fin n→ℝ,(∑ j∈A,compactMarginal (P j) (f j) u)^2
        ∂Measure.pi (fun _:Fin n=>volume.restrict (Ioi (0:ℝ))) :=by
  classical
  have he: (fun u:Fin n→ℝ=>(∑ j∈A,compactMarginal (P j) (f j) u)^2)=
    fun u=>∑ j∈A,∑ l∈A,compactMarginal (P j) (f j) u*compactMarginal (P l) (f l) u:=by
    funext u;rw [pow_two,Finset.sum_mul_sum]
  rw [he,integral_finsetSum A (fun j hj=>integrable_finsetSum A (fun l hl=>hInt j hj l hl)),
    integral_finsetSum A (fun j hj=>integrable_finsetSum A (fun l hl=>hPhys j hj l hl))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_finsetSum A (fun l hl=>hInt j hj l hl),integral_finsetSum A (fun l hl=>hPhys j hj l hl)]
  apply Finset.sum_congr rfl
  intro l hl
  exact compact_mixed_tensor_model_integral _ _ _ _ _ _ (hP j) (hP l) (ha j) (ha l) (hf j) (hf l)
#print axioms compact_mixed_gram
end
end Erdos287.CompactPole
