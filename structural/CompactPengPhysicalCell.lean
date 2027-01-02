import CompactPengPrimitiveMellinEnvelope
import CompactPengKernelFirstCell
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
set_option maxHeartbeats 1000000
/-- For any regularized primitive, absolute Fourier integrability and
its normalized envelope imply the exact positive-axis Mellin inversion. -/
theorem compact_actual_cell_inverse (f u:ℝ→ℝ) (h b:ℝ) (m:ℕ) (C:ℝ)
    (hh:0<h) (hf:Continuous f) (hu:Continuous u) (hStart:∀ x≤0,u x=1)
    (hEnd:∀ x≥1,u x=0) (hF:∀ x≥b,f x=0) (hm:3≤m) (hC:0≤C)
    (hFourier:∀ w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive f u h b t:ℝ):ℂ)) w‖≤C)
    (t:ℝ) (ht:0<t) :
    (f t:ℂ)=∫ s,compactPrimitiveMellin (fun t=>((kernelExtPrimitive f u h b t:ℝ):ℂ)) s*
      compactFrequency s*compactMellinExponential t s := by
  let P:ℝ→ℂ:=fun t=>((kernelExtPrimitive f u h b t:ℝ):ℂ)
  let F:ℝ→ℂ:=fun t=>(Real.exp t:ℂ)*P t
  have hcP:Continuous P:=by
    have hr:Continuous (kernelExtPrimitive f u h b):=by
      exact (kernel_ext_primitive_smooth f u h b 0 (contDiff_zero.mpr hf) (contDiff_zero.mpr hu)).continuous
    exact Complex.continuous_ofReal.comp hr
  have hc:Continuous F:=by unfold F; fun_prop
  have hs:tsupport F⊆Icc (-h/2) b:=by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hn
    have hz:kernelExtPrimitive f u h b x=0:=image_eq_zero_of_notMem_tsupport (fun hmem=>hn (kernel_ext_primitive_support f u h b hh hEnd hF hmem))
    exact hx (by simp [F,P,hz])
  have hi:Integrable F:=hc.integrable_of_hasCompactSupport (isCompact_Icc.of_isClosed_subset isClosed_closure hs)
  have hfc:Continuous (𝓕 F):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have hb:∀ w,(1+|w|)^m*‖𝓕 F w‖≤C:=by intro w;simpa [F,P,Complex.ofReal_mul] using hFourier w
  have hFI:Integrable (𝓕 F):=by
    have hn:Integrable (fun w=>‖𝓕 F w‖):=by simpa only [pow_zero,mul_one] using (compact_weighted_integral (𝓕 F) 0 m C hfc hC (by omega) hb).1
    exact (integrable_norm_iff hfc.aestronglyMeasurable).mp hn
  have henv := compact_primitive_mellin_envelope P m C hb
  obtain ⟨_,hI,hD⟩:=compact_primitive_mellin_integrable P m (8^m*C) hi hm (by positivity) henv
  have hinv := compact_primitive_mellin_inverse P hc hi hFI
  have hd : HasDerivAt P (-(f t:ℂ)) t:=by
    simpa only [P,Complex.ofReal_neg] using! (compact_primitive_hasDerivAt_positive f u h b t hh ht hf hStart).ofReal_comp
  exact compact_weighted_mellin_inverse _ P t _ hI hD hinv hd
#print axioms compact_actual_cell_inverse
end
end Erdos287.CompactPole
