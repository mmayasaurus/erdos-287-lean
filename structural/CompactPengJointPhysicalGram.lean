-- Coordinate reindexing follows Peng's Model/Reindex.lean (Apache 2.0).
import CompactPengPoleToGram
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
/-- Exact Gram representation of the normalized actual joint pole,
with arbitrary finite tensor cells and their exact inversion hypotheses. -/
theorem compact_joint_physical_gram {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    {N:ℝ} (hN:1<N) (a P f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k))
    (g:ℝ→ℂ) (hg:(∫ u,g u)=1)
    (hP:∀ i j,P i j 0=∫ s,a i j s*compactMellinExponential 0 s)
    (hD:∀ i j,Integrable (fun s=>a i j s*compactFrequency s))
    (hf:∀ i j t,0<t→f i j t=∫ s,a i j s*compactFrequency s*compactMellinExponential t s)
    (hInt:∀ j∈A,∀ l∈A,Integrable (compactMixedTensor (fun i=>a (e i) (j (e i))) (fun i=>a (e i) (l (e i)))))
    (hPhys:∀ j∈A,∀ l∈A,Integrable (fun u:Fin n→ℝ=>
      compactMarginal (fun i=>P (e i) (j (e i))) (fun i=>f (e i) (j (e i))) u*
      compactMarginal (fun i=>P (e i) (l (e i))) (fun i=>f (e i) (l (e i))) u)
      (Measure.pi (fun _:Fin n=>volume.restrict (Ioi (0:ℝ))))) :
    (∫ z,compactJointPoleIntegrand e N a A g z)=
      ∫ u:Fin n→ℝ,(∑ j∈A,compactMarginal (fun i=>P (e i) (j (e i))) (fun i=>f (e i) (j (e i))) u)^2
        ∂Measure.pi (fun _:Fin n=>volume.restrict (Ioi (0:ℝ))) :=by
  let C:=MeasurableEquiv.piCongrLeft (fun _:Fin k=>ℝ) e
  let E:=C.prodCongr C
  have hmp:=volume_measurePreserving_piCongrLeft (fun _:Fin k=>ℝ) e
  have hmpE:MeasurePreserving E volume volume:=hmp.prod hmp
  have hEval (s:(Fin 2⊕Fin n)→ℝ) (i:Fin 2⊕Fin n):C s (e i)=s i:=
    MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:Fin k=>ℝ) e s i
  rw [compact_joint_pole_integral_scale_free e hN a A g hg]
  calc
    _ = ∫ z:((Fin 2⊕Fin n)→ℝ)×((Fin 2⊕Fin n)→ℝ),∑ j∈A,∑ l∈A,
          compactMixedTensor (fun i=>a (e i) (j (e i))) (fun i=>a (e i) (l (e i))) z := by
      let F:((Fin k→ℝ)×(Fin k→ℝ))→ℂ:=fun z=>compactTensorDensity k a A z.1*compactTensorDensity k a A z.2*
        (∏ i:Fin n,compactFrequency (z.1 (e (.inr i)))*compactFrequency (z.2 (e (.inr i)))/
         (compactFrequency (z.1 (e (.inr i)))+compactFrequency (z.2 (e (.inr i)))))
      have hF : (fun z:(Fin k→ℝ)×(Fin k→ℝ)=>compactTensorDensity k a A z.1*compactTensorDensity k a A z.2*
          ∏ i,((1+(z.1 (e (.inr i)):ℂ)*Complex.I)*(1+(z.2 (e (.inr i)):ℂ)*Complex.I))/(2+((z.1 (e (.inr i)):ℂ)+(z.2 (e (.inr i)):ℂ))*Complex.I))=F:=by
        funext z
        unfold F
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        unfold compactFrequency
        congr 1 <;> ring
      rw [hF,←hmpE.integral_comp' F]
      apply integral_congr_ae
      exact Eventually.of_forall fun z=>by
        change F (C z.1,C z.2)=_
        unfold F
        rw [compact_pole_tensor_expansion e a A]
        simp_rw [hEval]
    _ = _:=compact_mixed_gram A (fun j i=>a (e i) (j (e i))) (fun j i=>P (e i) (j (e i)))
      (fun j i=>f (e i) (j (e i))) (fun j i=>hP _ _) (fun j i=>hD _ _) (fun j i t ht=>hf _ _ t ht) hInt hPhys
#print axioms compact_joint_physical_gram
end
end Erdos287.CompactPole
