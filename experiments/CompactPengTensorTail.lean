import CompactPengTensorIntegral
open MeasureTheory Set Filter
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 0

def compactHighFrequency (k:ℕ) (H:ℝ) : Set ((Fin k→ℝ)×(Fin k→ℝ)) :=
  {z | ∃ i, H < |z.1 i| ∨ H < |z.2 i|}

theorem compact_highFrequency_measurable (k:ℕ) (H:ℝ) :
    MeasurableSet (compactHighFrequency k H) := by
  unfold compactHighFrequency
  simp_rw [ofPred_exists,ofPred_or]
  apply MeasurableSet.iUnion
  intro i
  exact (measurableSet_lt measurable_const (by fun_prop)).union
    (measurableSet_lt measurable_const (by fun_prop))

theorem compact_frequency_weight_one (k r:ℕ) (s:Fin k→ℝ) :
    1≤compactFrequencyWeight k r s :=
  Finset.one_le_prod₀ (fun i _=>one_le_pow₀ (by linarith [abs_nonneg (s i)]))

theorem compact_frequency_weight_coord (k r:ℕ) (s:Fin k→ℝ) (i:Fin k) :
    (1+|s i|)^r≤compactFrequencyWeight k r s := by
  calc
    _≤∏ j:Fin k,max ((1+|s j|)^r) 1:=Finset.le_prod_max_one (Finset.mem_univ i) _
    _=_:=by
      apply Finset.prod_congr rfl
      intro j _
      exact max_eq_left (one_le_pow₀ (by linarith [abs_nonneg (s j)]))

theorem compact_high_frequency_weight (k q:ℕ) {H:ℝ} (hH:0≤H)
    {z:(Fin k→ℝ)×(Fin k→ℝ)} (hz:z∈compactHighFrequency k H) :
    (1+H)^q≤compactFrequencyWeight k q z.1*compactFrequencyWeight k q z.2 := by
  obtain ⟨i,hi|hi⟩:=hz
  · calc
      _≤(1+|z.1 i|)^q:=pow_le_pow_left₀ (by linarith) (by linarith) _
      _≤compactFrequencyWeight k q z.1:=compact_frequency_weight_coord k q z.1 i
      _≤_:=le_mul_of_one_le_right (by unfold compactFrequencyWeight; positivity) (compact_frequency_weight_one _ _ _)
  · calc
      _≤(1+|z.2 i|)^q:=pow_le_pow_left₀ (by linarith) (by linarith) _
      _≤compactFrequencyWeight k q z.2:=compact_frequency_weight_coord k q z.2 i
      _≤_:=le_mul_of_one_le_left (by unfold compactFrequencyWeight; positivity) (compact_frequency_weight_one _ _ _)

theorem compact_weighted_pair_tail (k r q m:ℕ)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (hk:26≤k)
    (hr:r+q+2≤m) (hf:∀ i j,Continuous (f i j))
    (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3))
    (H:ℝ) (hH:0≤H) :
    (∫ z in compactHighFrequency k H,
      compactTensorNorm k r f A z.1*compactTensorNorm k r f A z.2)≤
      (2:ℝ)^(k^5)/(1+H)^q := by
  let g (t:ℕ) (z:(Fin k→ℝ)×(Fin k→ℝ)):=compactTensorNorm k t f A z.1*compactTensorNorm k t f A z.2
  have hg0:∀ t z,0≤g t z:=by intro t z; unfold g compactTensorNorm compactFrequencyWeight; positivity
  obtain ⟨hir,_⟩:=compact_weighted_pair_integral k r m f A hk (by omega) hf h
  obtain ⟨hiq,hb⟩:=compact_weighted_pair_integral k (r+q) m f A hk hr hf h
  have hden:0<(1+H)^q:=pow_pos (by linarith) _
  have hmul:∀ z, g (r+q) z=g r z*(compactFrequencyWeight k q z.1*compactFrequencyWeight k q z.2):=by
    intro z
    unfold g compactTensorNorm compactFrequencyWeight
    simp only [pow_add,Finset.prod_mul_distrib]
    ring
  change (∫ z in compactHighFrequency k H,g r z)≤_
  calc
    _≤∫ z in compactHighFrequency k H,((1+H)^q)⁻¹*g (r+q) z:=by
      apply setIntegral_mono_on hir.integrableOn ((hiq.const_mul _).integrableOn) (compact_highFrequency_measurable _ _)
      intro z hz
      change g r z ≤ ((1+H)^q)⁻¹*g (r+q) z
      rw [mul_comm ((1+H)^q)⁻¹,←div_eq_mul_inv]
      apply (le_div_iff₀ hden).mpr
      rw [hmul]
      exact mul_le_mul_of_nonneg_left (compact_high_frequency_weight k q hH hz) (hg0 _ _)
    _=((1+H)^q)⁻¹*∫ z in compactHighFrequency k H,g (r+q) z:=integral_const_mul _ _
    _≤((1+H)^q)⁻¹*∫ z,g (r+q) z:=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hiq (Eventually.of_forall (hg0 _))) (inv_nonneg.mpr hden.le)
    _≤_:=by rw [div_eq_mul_inv,mul_comm ((2:ℝ)^(k^5))];exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hden.le)

#print axioms compact_weighted_pair_tail
end
end Erdos287.CompactPole
