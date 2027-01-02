import CompactPengAugmentedPairIntegral
open MeasureTheory Set Filter
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 100000
theorem compact_aug_pair_tail (k r q m:ℕ)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ)
    (hk:26≤k) (hr:r+q+2≤m) (hf:∀ i j,Continuous (f i j))
    (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3))
    (hg:Continuous g) (hb:∀ s,4*((1+|s|)^m*‖g s‖)≤(2:ℝ)^(k^3))
    (H:ℝ) (hH:0≤H) :
    (∫ z in compactAugHighFrequency k H,compactAugPairNorm k r f A g z)≤
      (2:ℝ)^(k^5+2*k^3)/(1+H)^q := by
  let F:=fun t=>compactAugPairNorm k t f A g
  have hF0:∀ t z,0≤F t z:=by intro t z;unfold F compactAugPairNorm compactTensorNorm compactFrequencyWeight compactAuxNorm; positivity
  obtain ⟨hir,_⟩:=compact_aug_pair_integral k r m f A g hk (by omega) hf h hg hb
  obtain ⟨hiq,hqb⟩:=compact_aug_pair_integral k (r+q) m f A g hk hr hf h hg hb
  have hmul:∀ z, F (r+q) z=F r z*((compactFrequencyWeight k q z.1.1*compactFrequencyWeight k q z.1.2)*
      ((1+|z.2.1|)^q*(1+|z.2.2|)^q)):=by
    intro z
    unfold F compactAugPairNorm compactTensorNorm compactFrequencyWeight compactAuxNorm
    simp only [pow_add,Finset.prod_mul_distrib]
    ring
  have hlarge:∀ z∈compactAugHighFrequency k H, (1+H)^q≤
      (compactFrequencyWeight k q z.1.1*compactFrequencyWeight k q z.1.2)*
      ((1+|z.2.1|)^q*(1+|z.2.2|)^q):=by
    intro z hz
    have ha:1≤compactFrequencyWeight k q z.1.1*compactFrequencyWeight k q z.1.2:=
      one_le_mul_of_one_le_of_one_le (compact_frequency_weight_one _ _ _) (compact_frequency_weight_one _ _ _)
    have hb1:1≤(1+|z.2.1|)^q:=one_le_pow₀ (by linarith [abs_nonneg z.2.1])
    have hb2:1≤(1+|z.2.2|)^q:=one_le_pow₀ (by linarith [abs_nonneg z.2.2])
    rcases hz with h1|h2|h3
    · exact (compact_high_frequency_weight k q hH h1).trans
        (le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hb1 hb2))
    · calc
        _≤(1+|z.2.1|)^q:=pow_le_pow_left₀ (by linarith) (by linarith) _
        _≤(1+|z.2.1|)^q*(1+|z.2.2|)^q:=le_mul_of_one_le_right (by positivity) hb2
        _≤_:=le_mul_of_one_le_left (by positivity) ha
    · calc
        _≤(1+|z.2.2|)^q:=pow_le_pow_left₀ (by linarith) (by linarith) _
        _≤(1+|z.2.1|)^q*(1+|z.2.2|)^q:=le_mul_of_one_le_left (by positivity) hb1
        _≤_:=le_mul_of_one_le_left (by positivity) ha
  have hden:0<(1+H)^q:=pow_pos (by linarith) _
  change (∫ z in compactAugHighFrequency k H,F r z)≤_
  calc
    _≤∫ z in compactAugHighFrequency k H,((1+H)^q)⁻¹*F (r+q) z:=by
      apply setIntegral_mono_on hir.integrableOn ((hiq.const_mul _).integrableOn) (compact_aug_high_measurable _ _)
      intro z hz
      change F r z ≤ ((1+H)^q)⁻¹*F (r+q) z
      rw [mul_comm ((1+H)^q)⁻¹,←div_eq_mul_inv]
      apply (le_div_iff₀ hden).mpr
      rw [hmul]
      exact mul_le_mul_of_nonneg_left (hlarge z hz) (hF0 _ _)
    _=((1+H)^q)⁻¹*∫ z in compactAugHighFrequency k H,F (r+q) z:=integral_const_mul _ _
    _≤((1+H)^q)⁻¹*∫ z,F (r+q) z:=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hiq (Eventually.of_forall (hF0 _))) (inv_nonneg.mpr hden.le)
    _≤_:=by rw [div_eq_mul_inv,mul_comm ((2:ℝ)^(k^5+2*k^3))];exact mul_le_mul_of_nonneg_left hqb (inv_nonneg.mpr hden.le)

#print axioms compact_aug_pair_integral
#print axioms compact_aug_pair_tail
end
end Erdos287.CompactPole
