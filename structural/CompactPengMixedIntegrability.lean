import CompactPengJointPhysicalGram
import CompactPengPrimitiveMellinEnvelope
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
/-- The mixed pole integrand is integrable whenever each density and its
first weighted moment are integrable. No cancellation is needed. -/
theorem compact_mixed_coordinate_integrable {m n:ℕ} (a b:(Fin m⊕Fin n)→ℝ→ℂ)
    (ha:∀ i,Integrable (a i)) (hb:∀ i,Integrable (b i))
    (hA:∀ i,Integrable (fun s=>a i s*compactFrequency s))
    (hB:∀ i,Integrable (fun s=>b i s*compactFrequency s)) (i:Fin m⊕Fin n) :
    Integrable (compactMixedTerm a b i) :=by
  cases i with
  | inl i =>
    change Integrable (fun z:ℝ×ℝ=>a (.inl i) z.1*b (.inl i) z.2) (volume.prod volume)
    exact (ha _).mul_prod (hb _)
  | inr i =>
    let A:ℝ→ℂ:=fun s=>a (.inr i) s*compactFrequency s
    let B:ℝ→ℂ:=fun s=>b (.inr i) s*compactFrequency s
    have hi:Integrable (fun z:ℝ×ℝ=>A z.1*B z.2) (volume.prod volume):=(hA _).mul_prod (hB _)
    change Integrable (fun z:ℝ×ℝ=>a (.inr i) z.1*b (.inr i) z.2*(compactFrequency z.1*compactFrequency z.2/(compactFrequency z.1+compactFrequency z.2))) (volume.prod volume)
    have hEq:(fun z:ℝ×ℝ=>a (.inr i) z.1*b (.inr i) z.2*(compactFrequency z.1*compactFrequency z.2/(compactFrequency z.1+compactFrequency z.2)))=
      fun z=>A z.1*B z.2/(compactFrequency z.1+compactFrequency z.2):=by funext z;unfold A B;ring
    rw [hEq]
    apply hi.norm.mono'
    · have hden:Continuous (fun z:ℝ×ℝ=>compactFrequency z.1+compactFrequency z.2):=by unfold compactFrequency;fun_prop
      exact hi.aestronglyMeasurable.mul (hden.inv₀ (fun z=>by
        intro hz;have hr:=congrArg Complex.re hz;simp [compactFrequency,Complex.mul_re] at hr)).aestronglyMeasurable
    · exact Eventually.of_forall fun z=>by
        rw [norm_div]
        apply div_le_self (norm_nonneg _)
        have hp : (compactFrequency z.1+compactFrequency z.2).re=2:=by norm_num [compactFrequency,Complex.mul_re]
        have hh:=Complex.abs_re_le_norm (compactFrequency z.1+compactFrequency z.2)
        rw [hp,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hh
        linarith

theorem compact_mixed_tensor_integrable {m n:ℕ} (a b:(Fin m⊕Fin n)→ℝ→ℂ)
    (ha:∀ i,Integrable (a i)) (hb:∀ i,Integrable (b i))
    (hA:∀ i,Integrable (fun s=>a i s*compactFrequency s))
    (hB:∀ i,Integrable (fun s=>b i s*compactFrequency s)) :
    Integrable (compactMixedTensor a b) :=by
  let e:=MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m⊕Fin n)
  have hmp:=volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m⊕Fin n)
  apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
  have hi:=Integrable.fintype_prod (fun i=>compact_mixed_coordinate_integrable a b ha hb hA hB i)
  rw [←volume_pi] at hi
  simpa only [compactMixedTensor,Function.comp_def,e,MeasurableEquiv.arrowProdEquivProdArrow,
    MeasurableEquiv.coe_mk,Equiv.arrowProdEquivProdArrow_apply,Prod.mk.eta] using hi

/-- Continuous compactly supported physical cells have integrable cross terms,
so the Gram identity does not require a separate physical integrability assumption. -/
theorem compact_marginal_pair_integrable {m n:ℕ} (P Q f g:(Fin m⊕Fin n)→ℝ→ℂ)
    (hf:∀ i:Fin n,Continuous (f (.inr i))) (hg:∀ i:Fin n,Continuous (g (.inr i)))
    (hs:∀ i:Fin n,HasCompactSupport (f (.inr i))) :
    Integrable (fun u:Fin n→ℝ=>compactMarginal P f u*compactMarginal Q g u)
      (Measure.pi (fun _:Fin n=>volume.restrict (Ioi (0:ℝ)))) :=by
  have hpair(i:Fin n):Integrable (fun t=>f (.inr i) t*g (.inr i) t) (volume.restrict (Ioi (0:ℝ))):=by
    have hcont:Continuous (fun t=>f (.inr i) t*g (.inr i) t):=(hf i).mul (hg i)
    exact (hcont.integrable_of_hasCompactSupport (hs i).mul_right).integrableOn
  have he:(fun u:Fin n→ℝ=>compactMarginal P f u*compactMarginal Q g u)=
      fun u=>(∏ i:Fin m,P (.inl i) 0*Q (.inl i) 0)*∏ i:Fin n,f (.inr i) (u i)*g (.inr i) (u i):=by
    funext u;unfold compactMarginal;rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib];ring
  rw [he]
  exact (Integrable.fintype_prod (μ:=fun _:Fin n=>volume.restrict (Ioi (0:ℝ))) hpair).const_mul _
#print axioms compact_mixed_coordinate_integrable
#print axioms compact_mixed_tensor_integrable
#print axioms compact_marginal_pair_integrable
end
end Erdos287.CompactPole
