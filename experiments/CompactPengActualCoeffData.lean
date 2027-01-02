import CompactPengMarkedFiniteSum
import CompactPengConcreteMomentData
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
set_option maxHeartbeats 1000000

/-- All divisor heights are valid arguments to the same primitive inverse. -/
theorem compact_safe_cell_coeff_data (u:ℝ→ℝ) (h a c b N:ℝ) (m:ℕ) (C:ℝ)
    (hh:0<h) (hu:ContDiff ℝ m u) (hEnd:∀ x≥1,u x=0)
    (hab:1≤b/h+a) (hcb:1≤b/h+c) (hm:3≤m) (hC:0≤C)
    (hFourier:∀ w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (kernelSafeCell u h a c) u h b t:ℝ):ℂ)) w‖≤C) :
    let P:ℝ→ℂ:=fun t=>((kernelExtPrimitive (kernelSafeCell u h a c) u h b t:ℝ):ℂ)
    ∀ d:ℕ,(∫ s,compactPrimitiveMellin P s*oneDivisorFactor N d s)=
      (ArithmeticFunction.moebius d:ℂ)*P (Real.log d/Real.log N) :=by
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
  dsimp only
  intro d
  exact compact_primitive_divisor_coeff P N d hc hi hFI

theorem compact_small_mellin_coeff_of_cutoff (u:ℝ→ℝ) (a R N:ℝ)
    (ha:0<a) (ha':a≤1/2) (hR:0≤R)
    (hu:ContDiff ℝ 2 u)
    (hU:∀ j≤(2:ℕ),∀ x:ℝ,|iteratedDeriv j u x|≤R^j)
    (hEnd:∀ t≥1,u t=0) (d:ℕ) :
    (∫ s,compactSmallMellin u a s*oneDivisorFactor N d s)=
      (ArithmeticFunction.moebius d:ℂ)*(compactSmallProfile u a (Real.log d/Real.log N):ℝ) :=by
  let f:ℝ→ℂ:=fun t=>((Real.exp t*compactSmallProfile u a t:ℝ):ℂ)
  have hcu : Continuous u := hu.continuous
  have hf:Continuous f:=by unfold f compactSmallProfile; fun_prop
  have hs:tsupport f⊆Icc (-1:ℝ) 1:=by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hnot
    have hZ:f t=0:=by
      by_cases h:t < -1
      · have harg:1≤-4*t/a-1:=by
          have hh:2≤-4*t/a := (le_div_iff₀ ha).2 (by linarith)
          linarith
        change ((Real.exp t*(u (-4*t/a-1)*u (t/a-1)):ℝ):ℂ)=0
        rw [hEnd _ harg]; push_cast; ring
      · have h':1<t:=by
          exact lt_of_not_ge (fun hh=>hnot ⟨le_of_not_gt h,hh⟩)
        have harg:1≤t/a-1:=by
          have hh:2≤t/a := (le_div_iff₀ ha).2 (by linarith)
          linarith
        change ((Real.exp t*(u (-4*t/a-1)*u (t/a-1)):ℝ):ℂ)=0
        rw [hEnd _ harg]; push_cast; ring
    exact ht hZ
  have hcompact:HasCompactSupport f:=isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hi:Integrable f:=hf.integrable_of_hasCompactSupport hcompact
  have hF:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have hbound : ∀ w : ℝ, (1+|w|)^2*‖𝓕 f w‖ ≤ 4*2^2*(3*(1+5*R/a)^2) := by
    intro w
    exact compact_small_profile_fourier u a R w 2 ha ha' hR hu hU hEnd
  have hFI : Integrable (𝓕 f) := by
    have h := (compact_weighted_integral (𝓕 f) 0 2 (4*2^2*(3*(1+5*R/a)^2)) hF (by positivity) (by omega) hbound).1
    have hb : Integrable (fun s ↦ ‖𝓕 f s‖) := by simpa only [pow_zero,mul_one] using h
    exact (integrable_norm_iff hF.aestronglyMeasurable).mp hb
  exact compact_small_mellin_coefficient u a N d hf hi hFI
#print axioms compact_safe_cell_coeff_data
#print axioms compact_small_mellin_coeff_of_cutoff
end
end Erdos287.CompactPole
