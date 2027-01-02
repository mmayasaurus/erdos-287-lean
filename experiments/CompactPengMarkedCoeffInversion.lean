import CompactPengCappedStateFactor
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
/-- Exact inverse primitives at the marked coordinate are obtained by
integrating the auxiliary Mellin factor, while the physical tensor
coordinate contributes its value at zero. -/
theorem compact_marked_coefficient_factor {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (N:ℝ) (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ)
    (d:Fin k→ℕ)
    (hI:∀ i j,Integrable (fun s=>f i j s*if i=e (.inl 0) ∨ i=e (.inl 1) then 1 else oneDivisorFactor N (d i) s)) :
    compactMarkedCoeff e N f A g d =
      (oneDivisorFactor N (d (e (.inl 0))) 0) *
        (∫ u,g u*oneDivisorFactor N (d (e (.inl 1))) u) *
        ∑ j∈A,∏ i,∫ s,f i (j i) s*(if i=e (.inl 0) ∨ i=e (.inl 1) then 1 else oneDivisorFactor N (d i) s) :=by
  classical
  let c:=e (.inl 0)
  let b:=e (.inl 1)
  have hcb:c≠b:=by
    unfold c b
    exact fun h=>by injection e.injective h with h'; exact (by decide : (0:Fin 2)≠1) h'
  let M:Fin k→ℝ→ℂ:=fun i s=>if i=c∨i=b then 1 else oneDivisorFactor N (d i) s
  have hFactor(s:Fin k→ℝ)(u:ℝ):
      divisorMellinFactor N d (compactExpandedFrequency e s u)=
      oneDivisorFactor N (d c) 0*oneDivisorFactor N (d b) u*∏ i,M i (s i):=by
    unfold divisorMellinFactor
    let F:Fin k→ℂ:=fun i=>if i=c then oneDivisorFactor N (d c) 0 else 1
    let G:Fin k→ℂ:=fun i=>if i=b then oneDivisorFactor N (d b) u else 1
    have he:(∏ i,oneDivisorFactor N (d i) (compactExpandedFrequency e s u i))=
      ∏ i,F i*G i*M i (s i):=by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨j,rfl⟩:=e.surjective i
      cases j with
      | inl j => fin_cases j <;> simp [F,G,M,c,b,compactExpandedFrequency]
      | inr j => simp [F,G,M,c,b,compactExpandedFrequency]
    rw [he,Finset.prod_mul_distrib,Finset.prod_mul_distrib]
    simp [F,G,Finset.prod_ite_eq]
  let H: (Fin k→ℝ)→ℂ:=fun s=>compactTensorDensity k f A s*∏ i,M i (s i)
  let J:ℝ→ℂ:=fun u=>g u*oneDivisorFactor N (d b) u
  have he:(fun z:(Fin k→ℝ)×ℝ=>compactTensorDensity k f A z.1*g z.2*
      divisorMellinFactor N d (compactExpandedFrequency e z.1 z.2))=
      fun z=>oneDivisorFactor N (d c) 0*(H z.1*J z.2):=by
    funext z; rw [hFactor]; unfold H J; ring
  unfold compactMarkedCoeff
  rw [he,integral_const_mul]
  have hprod : (∫ z:(Fin k→ℝ)×ℝ,H z.1*J z.2)=(∫ s,H s)*(∫ u,J u):=integral_prod_mul H J
  rw [hprod]
  have hH:(∫ s,H s)=∑ j∈A,∏ i,∫ s,f i (j i) s*M i s:=by
    unfold H compactTensorDensity
    simp_rw [Finset.sum_mul,←Finset.prod_mul_distrib]
    have hi(j:Fin k→Fin k):Integrable (fun s:Fin k→ℝ=>∏ i,f i (j i) (s i)*M i (s i)):=by
      have h:=Integrable.fintype_prod (fun i=>hI i (j i))
      rwa [←volume_pi] at h
    rw [integral_finsetSum A (fun j _=>hi j)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_fintype_prod_volume_eq_prod (fun i:Fin k=>fun s:ℝ=>f i (j i) s*M i s)]
  rw [hH]
  unfold J M b c
  ring
#print axioms compact_marked_coefficient_factor
end
end Erdos287.CompactPole
