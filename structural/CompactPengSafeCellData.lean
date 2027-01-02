import CompactPengPhysicalCell
import CompactPengKernelFirstCell
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
set_option maxHeartbeats 1000000
/-- A safe cell with the two shifts fully zero at the right endpoint
and the usual left protection is compactly supported. -/
theorem compact_safe_cell_end (u:ℝ→ℝ) (h a c b:ℝ) (hh:0<h)
    (hU:∀ t≥1,u t=0) (hab:1≤b/h+a) (hcb:1≤b/h+c) :
    ∀ t≥b,kernelSafeCell u h a c t=0 :=by
  intro t ht
  have h1:b/h≤t/h:=div_le_div_of_nonneg_right ht hh.le
  unfold kernelSafeCell
  rw [hU _ (by linarith : 1≤t/h+a),hU _ (by linarith : 1≤t/h+c)]
  ring

theorem compact_safe_cell_support (u:ℝ→ℝ) (h a c b:ℝ) (hh:0<h)
    (hU:∀ t≥1,u t=0) (hab:1≤b/h+a) (hcb:1≤b/h+c) :
    HasCompactSupport (fun t:ℝ=>(kernelSafeCell u h a c t:ℂ)):=by
  apply (isCompact_Icc (a := -h/2) (b := b)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  have hz:kernelSafeCell u h a c t=0:=by
    by_cases ht':t≤-h/2
    · exact kernel_safe_cell_zero_left u h a c t hh hU ht'
    · exact compact_safe_cell_end u h a c b hh hU hab hcb t (by by_contra! hh';exact hn ⟨by linarith,hh'.le⟩)
  exact ht (by simp [hz])

/-- Package all inversion/integrability data for a concrete safe cell,
with a raw Fourier envelope as the sole analytic input. -/
theorem compact_safe_cell_data (u:ℝ→ℝ) (h a c b:ℝ) (m:ℕ) (C:ℝ)
    (hh:0<h) (hu:ContDiff ℝ m u) (hStart:∀ x≤0,u x=1) (hEnd:∀ x≥1,u x=0)
    (hab:1≤b/h+a) (hcb:1≤b/h+c) (hm:3≤m) (hC:0≤C)
    (hFourier:∀ w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (kernelSafeCell u h a c) u h b t:ℝ):ℂ)) w‖≤C) :
    let f:ℝ→ℝ:=kernelSafeCell u h a c
    let P:ℝ→ℂ:=fun t=>((kernelExtPrimitive f u h b t:ℝ):ℂ)
    let d:=compactPrimitiveMellin P
    (P 0=∫ s,d s*compactMellinExponential 0 s) ∧
    Integrable d ∧ Integrable (fun s=>d s*compactFrequency s) ∧
    (∀ t>0,(f t:ℂ)=∫ s,d s*compactFrequency s*compactMellinExponential t s) ∧
    Continuous (fun t=>(f t:ℂ)) ∧ HasCompactSupport (fun t=>(f t:ℂ)) :=by
  let f:=kernelSafeCell u h a c
  let P:ℝ→ℂ:=fun t=>((kernelExtPrimitive f u h b t:ℝ):ℂ)
  let F:ℝ→ℂ:=fun t=>(Real.exp t:ℂ)*P t
  have hfc:Continuous f:=(kernel_safe_cell_smooth u h a c m hh hu hEnd).continuous
  have hF:=compact_safe_cell_end u h a c b hh hEnd hab hcb
  have hcP:Continuous P:=Complex.continuous_ofReal.comp ((kernel_ext_primitive_smooth f u h b 0 (contDiff_zero.mpr hfc) (contDiff_zero.mpr hu.continuous)).continuous)
  have hc:Continuous F:=by unfold F;fun_prop
  have hs:tsupport F⊆Icc (-h/2) b:=by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hn
    have hz:kernelExtPrimitive f u h b x=0:=image_eq_zero_of_notMem_tsupport (fun hmem=>hn (kernel_ext_primitive_support f u h b hh hEnd hF hmem))
    exact hx (by simp [F,P,hz])
  have hi:Integrable F:=hc.integrable_of_hasCompactSupport (isCompact_Icc.of_isClosed_subset isClosed_closure hs)
  have hfc':Continuous (𝓕 F):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have hb:∀ w,(1+|w|)^m*‖𝓕 F w‖≤C:=by intro w;simpa [F,P,Complex.ofReal_mul,f] using hFourier w
  have hFI:Integrable (𝓕 F):=by
    have hn:Integrable (fun w=>‖𝓕 F w‖):=by simpa only [pow_zero,mul_one] using (compact_weighted_integral (𝓕 F) 0 m C hfc' hC (by omega) hb).1
    exact (integrable_norm_iff hfc'.aestronglyMeasurable).mp hn
  have henv:=compact_primitive_mellin_envelope P m C hb
  obtain ⟨_,hI,hD⟩:=compact_primitive_mellin_integrable P m (8^m*C) hi hm (by positivity) henv
  refine ⟨compact_primitive_mellin_inverse P hc hi hFI 0,hI,hD,?_,Complex.continuous_ofReal.comp hfc,compact_safe_cell_support u h a c b hh hEnd hab hcb⟩
  intro t ht
  exact compact_actual_cell_inverse f u h b m C hh hfc hu.continuous hStart hEnd hF hm hC hFourier t ht
#print axioms compact_safe_cell_end
#print axioms compact_safe_cell_support
#print axioms compact_safe_cell_data
end
end Erdos287.CompactPole
