import CompactPengMellinDerivativeBridge
import CompactPengSmallMellinMass
import CompactPengKernelCutoffPrimitive
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
set_option maxHeartbeats 1000000

def compactPrimitiveMellin (P:ℝ→ℂ) (s:ℝ):ℂ :=
  ((2*Real.pi:ℝ):ℂ)⁻¹ * 𝓕 (fun t=> (Real.exp t:ℂ)*P t) (-s/(2*Real.pi))

/-- The exact normalized inverse, at every physical coordinate, not only zero. -/
theorem compact_primitive_mellin_inverse (P:ℝ→ℂ)
    (hc:Continuous (fun t:ℝ=>(Real.exp t:ℂ)*P t))
    (hi:Integrable (fun t:ℝ=>(Real.exp t:ℂ)*P t))
    (hFI:Integrable (𝓕 (fun t:ℝ=>(Real.exp t:ℂ)*P t))) (t:ℝ) :
    P t=∫ s,compactPrimitiveMellin P s*compactMellinExponential t s := by
  let F:ℝ→ℂ:=fun t=>(Real.exp t:ℂ)*P t
  let H:ℝ→ℂ:=fun w=>Complex.exp (↑(2*Real.pi*w*t)*Complex.I)*𝓕 F w
  have hinv : (∫ w,H w)=F t:=by
    have h:=hi.fourierInv_fourier_eq hFI (hc.continuousAt (x:=t))
    rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at h
    convert h using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun w=>by
      dsimp [H]
      congr 2
      push_cast;ring
  have hp:0<2*Real.pi:=by positivity
  have he:∀ s, compactPrimitiveMellin P s*compactMellinExponential t s =
     (((2*Real.pi:ℝ):ℂ)⁻¹*(Real.exp (-t):ℂ))*H (-s/(2*Real.pi)) :=by
    intro s
    unfold compactPrimitiveMellin compactMellinExponential compactFrequency H F
    have hexp:Complex.exp (-(1+(s:ℂ)*Complex.I)*(t:ℂ)) =
        (Real.exp (-t):ℂ)*Complex.exp (↑(2*Real.pi*(-s/(2*Real.pi))*t)*Complex.I):=by
      rw [Complex.ofReal_exp,←Complex.exp_add]
      congr 1
      push_cast
      have hpC: (Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpC]
      ring
    rw [hexp]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  have hn:(∫ s,H (-s/(2*Real.pi)))=(2*Real.pi)•(∫ w,H w):=by
    have h:=Measure.integral_comp_div H (-(2*Real.pi))
    simpa only [div_neg,neg_div,abs_neg,abs_of_pos hp] using h
  rw [hn,hinv,Complex.real_smul]
  unfold F
  have hpC:((2*Real.pi:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr hp.ne'
  have hE:(Real.exp (-t):ℂ)*(Real.exp t:ℂ)=1:=by
    rw [←Complex.ofReal_mul,←Real.exp_add];simp
  symm
  calc
    _ = (((2*Real.pi:ℝ):ℂ)⁻¹*((2*Real.pi:ℝ):ℂ))*((Real.exp (-t):ℂ)*(Real.exp t:ℂ))*P t:=by ring
    _ = _:=by rw [inv_mul_cancel₀ hpC,hE];simp

/-- At every positive coordinate the cutoff primitive differentiates to the actual safe cell. -/
theorem compact_primitive_hasDerivAt_positive (f u:ℝ→ℝ) (h b t:ℝ)
    (hh:0<h) (ht:0<t) (hf:Continuous f) (hu:∀ x≤0,u x=1) :
    HasDerivAt (fun x=>kernelExtPrimitive f u h b x) (-f t) t:=by
  have hd:=intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable t b)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact kernel_ext_primitive_right f u h b x hh hu hx.le

#print axioms compact_primitive_mellin_inverse
#print axioms compact_primitive_hasDerivAt_positive
end
end Erdos287.CompactPole
