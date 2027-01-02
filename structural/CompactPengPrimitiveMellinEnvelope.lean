import CompactPengActualMellinInverse
import CompactPengWeightedTensor
open MeasureTheory Set Filter
open scoped FourierTransform
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 1000000
/-- The correct angular-frequency rescaling only costs eight per derivative. -/
theorem compact_primitive_mellin_envelope (P:ℝ→ℂ) (m:ℕ) (C:ℝ)
    (h:∀ w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>(Real.exp t:ℂ)*P t) w‖≤C) (s:ℝ) :
    (1+|s|)^m*‖compactPrimitiveMellin P s‖≤8^m*C := by
  let w:ℝ:=-s/(2*Real.pi)
  let F:ℝ→ℂ:=fun t=>(Real.exp t:ℂ)*P t
  have hp:0<2*Real.pi:=by positivity
  have hp1:1≤2*Real.pi:=by linarith [Real.pi_gt_three]
  have hw:|s|=(2*Real.pi)*|w|:=by dsimp [w];rw [abs_div,abs_neg,abs_of_pos hp];field_simp
  have hb8:1+|s|≤8*(1+|w|):=by rw [hw];nlinarith [abs_nonneg w,Real.pi_lt_four]
  have hn:‖compactPrimitiveMellin P s‖≤‖𝓕 F w‖:=by
    unfold compactPrimitiveMellin
    change ‖((2*Real.pi:ℝ):ℂ)⁻¹*𝓕 F w‖≤_
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hp1) (norm_nonneg _)).trans_eq (one_mul _)
  calc
    _≤(8*(1+|w|))^m*‖𝓕 F w‖:=by gcongr
    _=8^m*((1+|w|)^m*‖𝓕 F w‖):=by rw [mul_pow,mul_assoc]
    _≤8^m*C:=mul_le_mul_of_nonneg_left (h w) (by positivity)

theorem compact_primitive_mellin_integrable (P:ℝ→ℂ) (m:ℕ) (C:ℝ)
    (hi:Integrable (fun t:ℝ=>(Real.exp t:ℂ)*P t)) (hm:3≤m) (hC:0≤C)
    (h:∀ s,(1+|s|)^m*‖compactPrimitiveMellin P s‖≤C) :
    Continuous (compactPrimitiveMellin P) ∧ Integrable (compactPrimitiveMellin P) ∧
    Integrable (fun s=>compactPrimitiveMellin P s*compactFrequency s) := by
  have hF:Continuous (𝓕 (fun t:ℝ=>(Real.exp t:ℂ)*P t)):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have hf:Continuous (compactPrimitiveMellin P):=by unfold compactPrimitiveMellin; exact continuous_const.mul (hF.comp (by fun_prop))
  have h0: Integrable (fun s=>‖compactPrimitiveMellin P s‖):=by
    simpa only [pow_zero,mul_one] using (compact_weighted_integral (compactPrimitiveMellin P) 0 m C hf hC (by omega) h).1
  have h1:Integrable (fun s=>‖compactPrimitiveMellin P s‖*(1+|s|)):=by
    simpa only [pow_one] using (compact_weighted_integral (compactPrimitiveMellin P) 1 m C hf hC hm h).1
  refine ⟨hf,(integrable_norm_iff hf.aestronglyMeasurable).mp h0,?_⟩
  apply h1.mono'
  · exact (hf.mul (by unfold compactFrequency;fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun s=>by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      unfold compactFrequency
      exact (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,norm_one,mul_one])
#print axioms compact_primitive_mellin_envelope
#print axioms compact_primitive_mellin_integrable
end
end Erdos287.CompactPole
