import CompactPengMixedIntegrability
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
/-- Remove the separate cross-integrability assumptions using the actual
weighted coefficient and compact physical cell hypotheses. -/
theorem compact_joint_physical_gram_ready {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    {N:ℝ} (hN:1<N) (a P f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k))
    (g:ℝ→ℂ) (hg:(∫ u,g u)=1)
    (hP:∀ i j,P i j 0=∫ s,a i j s*compactMellinExponential 0 s)
    (ha:∀ i j,Integrable (a i j))
    (hD:∀ i j,Integrable (fun s=>a i j s*compactFrequency s))
    (hf:∀ i j t,0<t→f i j t=∫ s,a i j s*compactFrequency s*compactMellinExponential t s)
    (hcont:∀ i j,Continuous (f i j)) (hs:∀ i j,HasCompactSupport (f i j)) :
    (∫ z,compactJointPoleIntegrand e N a A g z)=
      ∫ u:Fin n→ℝ,(∑ j∈A,compactMarginal (fun i=>P (e i) (j (e i))) (fun i=>f (e i) (j (e i))) u)^2
        ∂Measure.pi (fun _:Fin n=>volume.restrict (Ioi (0:ℝ))) :=by
  exact compact_joint_physical_gram e hN a P f A g hg hP hD hf
    (fun j _ l _=>compact_mixed_tensor_integrable (fun i=>a (e i) (j (e i))) (fun i=>a (e i) (l (e i)))
        (fun i=>ha (e i) (j (e i))) (fun i=>ha (e i) (l (e i))) (fun i=>hD (e i) (j (e i))) (fun i=>hD (e i) (l (e i))))
    (fun j _ l _=>compact_marginal_pair_integrable (fun i=>P (e i) (j (e i))) (fun i=>P (e i) (l (e i)))
        (fun i=>f (e i) (j (e i))) (fun i=>f (e i) (l (e i)))
        (fun i=>hcont (e (.inr i)) (j (e (.inr i)))) (fun i=>hcont (e (.inr i)) (l (e (.inr i)))) (fun i=>hs (e (.inr i)) (j (e (.inr i)))))
#print axioms compact_joint_physical_gram_ready
end
end Erdos287.CompactPole
