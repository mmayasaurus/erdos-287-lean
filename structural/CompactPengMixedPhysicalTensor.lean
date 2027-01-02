-- Adapted from Peng's Model/MarginalTensor.lean (Apache 2.0).
import CompactPengPhysicalCellPair
import Mathlib.MeasureTheory.Integral.Pi
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000

def compactMixedTerm {m n:ℕ} (a b:(Fin m⊕Fin n)→ℝ→ℂ)
    (i:Fin m⊕Fin n) (z:ℝ×ℝ):ℂ :=
  match i with
  | .inl _ => a i z.1*b i z.2
  | .inr _ => a i z.1*b i z.2*(compactFrequency z.1*compactFrequency z.2/(compactFrequency z.1+compactFrequency z.2))

def compactMixedTensor {m n:ℕ} (a b:(Fin m⊕Fin n)→ℝ→ℂ)
    (z:((Fin m⊕Fin n)→ℝ)×((Fin m⊕Fin n)→ℝ)):ℂ :=
  ∏ i,compactMixedTerm a b i (z.1 i,z.2 i)

def compactMarginal {m n:ℕ} (P f:(Fin m⊕Fin n)→ℝ→ℂ) (u:Fin n→ℝ):ℂ :=
    (∏ i:Fin m,P (.inl i) 0)*(∏ i:Fin n,f (.inr i) (u i))

/-- Tensor the retaining and vacant coordinate evaluations. The measures
and all cross-coordinate products are explicit. -/
theorem compact_mixed_tensor_model_integral {m n:ℕ} (a b P Q f g:(Fin m⊕Fin n)→ℝ→ℂ)
    (hP:∀ i:Fin m,P (.inl i) 0=∫ s,a (.inl i) s*compactMellinExponential 0 s)
    (hQ:∀ i:Fin m,Q (.inl i) 0=∫ s,b (.inl i) s*compactMellinExponential 0 s)
    (ha:∀ i:Fin n,Integrable (fun s=>a (.inr i) s*compactFrequency s))
    (hb:∀ i:Fin n,Integrable (fun s=>b (.inr i) s*compactFrequency s))
    (hf:∀ (i:Fin n) t,0<t→f (.inr i) t=∫ s,a (.inr i) s*compactFrequency s*compactMellinExponential t s)
    (hg:∀ (i:Fin n) t,0<t→g (.inr i) t=∫ s,b (.inr i) s*compactFrequency s*compactMellinExponential t s) :
    (∫ z,compactMixedTensor a b z)=∫ u:Fin n→ℝ,compactMarginal P f u*compactMarginal Q g u
       ∂Measure.pi (fun _:Fin n=>volume.restrict (Ioi (0:ℝ))) :=by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m⊕Fin n)
  have hmp:=volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m⊕Fin n)
  rw [←hmp.integral_comp' (compactMixedTensor a b)]
  change (∫ x:(Fin m⊕Fin n)→ℝ×ℝ,∏ i,compactMixedTerm a b i (x i))=_
  rw [integral_fintype_prod_volume_eq_prod,Fintype.prod_sum_type]
  simp only [compactMixedTerm]
  simp_rw [compact_vacant_pair (hP _) (hQ _),compact_physical_pair (ha _) (hb _) (hf _) (hg _)]
  have he:(fun u:Fin n→ℝ=>compactMarginal P f u*compactMarginal Q g u)=
      fun u=>(∏ i:Fin m,P (.inl i) 0*Q (.inl i) 0)*∏ i:Fin n,f (.inr i) (u i)*g (.inr i) (u i):=by
    funext u
    unfold compactMarginal
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
    ring
  have hprod := integral_fintype_prod_eq_prod
    (μ:=fun _:Fin n=>volume.restrict (Ioi (0:ℝ)))
    (fun i:Fin n=>fun t:ℝ=>f (.inr i) t*g (.inr i) t)
  rw [he,integral_const_mul,hprod]
#print axioms compact_mixed_tensor_model_integral
end
end Erdos287.CompactPole
