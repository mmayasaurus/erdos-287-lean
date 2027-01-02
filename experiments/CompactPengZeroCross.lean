import CompactPengMixedIntegrability
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
def compactZeroCross {k:ℕ} (a b:Fin k→ℝ→ℂ) (z:((Fin k→ℝ)×(Fin k→ℝ))):ℂ:=
  ∏ i,a i (z.1 i)*b i (z.2 i)*(compactFrequency (z.1 i)*compactFrequency (z.2 i)/(compactFrequency (z.1 i)+compactFrequency (z.2 i)))

theorem compact_zero_cross_integrable {k:ℕ} (a b:Fin k→ℝ→ℂ)
    (ha:∀ i,Integrable (fun s=>a i s*compactFrequency s))
    (hb:∀ i,Integrable (fun s=>b i s*compactFrequency s)):
    Integrable (compactZeroCross a b):=by
  let T:=MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)
  have hmp:=volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)
  apply (hmp.integrable_comp_emb T.measurableEmbedding).mp
  have hi(i:Fin k):Integrable (fun z:ℝ×ℝ=>a i z.1*b i z.2*(compactFrequency z.1*compactFrequency z.2/(compactFrequency z.1+compactFrequency z.2))):=by
    let A:ℝ→ℂ:=fun s=>a i s*compactFrequency s
    let B:ℝ→ℂ:=fun s=>b i s*compactFrequency s
    have hi:Integrable (fun z:ℝ×ℝ=>A z.1*B z.2) (volume.prod volume):=(ha i).mul_prod (hb i)
    have he:(fun z:ℝ×ℝ=>a i z.1*b i z.2*(compactFrequency z.1*compactFrequency z.2/(compactFrequency z.1+compactFrequency z.2)))=
      fun z=>A z.1*B z.2/(compactFrequency z.1+compactFrequency z.2):=by funext z;unfold A B;ring
    rw [he]
    change Integrable _ (volume.prod volume)
    apply hi.norm.mono'
    · have hden:Continuous (fun z:ℝ×ℝ=>compactFrequency z.1+compactFrequency z.2):=by unfold compactFrequency;fun_prop
      exact hi.aestronglyMeasurable.mul (hden.inv₀ (fun z=>by intro hz;have hr:=congrArg Complex.re hz;simp [compactFrequency,Complex.mul_re] at hr)).aestronglyMeasurable
    · exact Eventually.of_forall fun z=>by
        rw [norm_div]
        apply div_le_self (norm_nonneg _)
        have hp:(compactFrequency z.1+compactFrequency z.2).re=2:=by norm_num [compactFrequency,Complex.mul_re]
        have hh:=Complex.abs_re_le_norm (compactFrequency z.1+compactFrequency z.2)
        rw [hp,abs_of_nonneg (by norm_num:(0:ℝ)≤2)] at hh
        linarith
  have H:=Integrable.fintype_prod hi
  rw [←volume_pi] at H
  simpa only [compactZeroCross,Function.comp_def,T,MeasurableEquiv.arrowProdEquivProdArrow,MeasurableEquiv.coe_mk,Equiv.arrowProdEquivProdArrow_apply,Prod.mk.eta] using H

theorem compact_zero_cross_integral {k:ℕ} (a b f g:Fin k→ℝ→ℂ)
    (ha:∀ i,Integrable (fun s=>a i s*compactFrequency s))
    (hb:∀ i,Integrable (fun s=>b i s*compactFrequency s))
    (hf:∀ i t,0<t→f i t=∫ s,a i s*compactFrequency s*compactMellinExponential t s)
    (hg:∀ i t,0<t→g i t=∫ s,b i s*compactFrequency s*compactMellinExponential t s):
    (∫ z,compactZeroCross a b z)=∫ v:Fin k→ℝ,∏ i,f i (v i)*g i (v i) ∂Measure.pi (fun _:Fin k=>volume.restrict (Ioi (0:ℝ))) :=by
  let E:=MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)
  have hmp:=volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)
  rw [←hmp.integral_comp' (compactZeroCross a b)]
  change (∫ x:Fin k→ℝ×ℝ,∏ i,a i (x i).1*b i (x i).2*(compactFrequency (x i).1*compactFrequency (x i).2/(compactFrequency (x i).1+compactFrequency (x i).2)))=_
  rw [integral_fintype_prod_volume_eq_prod (fun i:Fin k=>fun z:ℝ×ℝ=>a i z.1*b i z.2*(compactFrequency z.1*compactFrequency z.2/(compactFrequency z.1+compactFrequency z.2)))]
  simp_rw [compact_physical_pair (ha _) (hb _) (hf _) (hg _)]
  exact (integral_fintype_prod_eq_prod (μ:=fun _:Fin k=>volume.restrict (Ioi (0:ℝ))) (fun i t=>f i t*g i t)).symm
#print axioms compact_zero_cross_integrable
#print axioms compact_zero_cross_integral
end
end Erdos287.CompactPole
