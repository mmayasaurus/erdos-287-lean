import CompactPengJointPointwise
namespace Erdos287.CompactPole
noncomputable section
open Erdos287.ZeroMomentMellin Erdos287.EulerFactors
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

theorem compact_retained_weight {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (s t : Fin k → ℝ) :
    (∏ r, (1 + |s (e (.inr r))|) * (1 + |t (e (.inr r))|)) ≤
    compactFrequencyWeight k 1 s * compactFrequencyWeight k 1 t := by
  unfold compactFrequencyWeight
  simp only [pow_one, ← Finset.prod_mul_distrib]
  let w : Fin k → ℝ := fun i ↦ (1 + |s i|) * (1 + |t i|)
  change (∏ r, w (e (.inr r))) ≤ ∏ i, w i
  have heq : (∏ i, w i) = ∏ r : Fin 2 ⊕ Fin n, w (e r) := by
    exact (Fintype.prod_equiv e (fun r ↦ w (e r)) w (fun _ ↦ rfl)).symm
  rw [heq, Fintype.prod_sum_type]
  have h1 : (1 : ℝ) ≤ ∏ i : Fin 2, w (e (.inl i)) := by
    calc
      _ = ∏ i : Fin 2, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) (fun i _ ↦ by
        dsimp [w]
        exact one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg (s (e (.inl i)))])
          (by linarith [abs_nonneg (t (e (.inl i))) ]))
  exact le_mul_of_one_le_left (by dsimp [w]; positivity) h1

theorem compact_aug_pair_norm_weight (k : ℕ) (f : Fin k → Fin k → ℝ → ℂ)
    (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ) (z : CompactAugCoord k) :
    ‖compactAugPairDensity k f A g z‖ *
      (compactFrequencyWeight k 1 z.1.1 * compactFrequencyWeight k 1 z.1.2) ≤
    compactAugPairNorm k 1 f A g z := by
  rw [compact_aug_density_norm]
  unfold compactAugPairNorm compactTensorNorm compactAuxNorm
  simp only [compactFrequencyWeight, pow_zero, pow_one, Finset.prod_const_one, mul_one]
  let X := ‖compactTensorDensity k f A z.1.1‖
  let Y := ‖compactTensorDensity k f A z.1.2‖
  let G := ‖g z.2.1‖
  let H := ‖g z.2.2‖
  let S : ℝ := ∏ i, (1 + |z.1.1 i|)
  let T : ℝ := ∏ i, (1 + |z.1.2 i|)
  change (X*Y)*(G*H)*(S*T) ≤ ((X*S)*(Y*T))*((G*(1+|z.2.1|))*(H*(1+|z.2.2|)))
  have haux : 1 ≤ (1 + |z.2.1|) * (1 + |z.2.2|) :=
    one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg z.2.1]) (by linarith [abs_nonneg z.2.2])
  have hb : 0 ≤ (X*Y)*(G*H)*(S*T) := by dsimp [X,Y,G,H,S,T]; positivity
  calc
    _ ≤ (X*Y)*(G*H)*(S*T) * ((1+|z.2.1|)*(1+|z.2.2|)) := le_mul_of_one_le_right hb haux
    _ = _ := by ring

theorem compact_pole_density_norm_le {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    {N : ℝ} (hN : 1 < N) (f : Fin k → Fin k → ℝ → ℂ)
    (A : Finset (Fin k → Fin k)) (g : ℝ → ℂ) (z : CompactAugCoord k) :
    ‖(Real.log N : ℂ)^n * compactAugPairDensity k f A g z *
      poleTensor N (fun r ↦ z.1.1 (e (.inr r))) (fun r ↦ z.1.2 (e (.inr r)))‖ ≤
    compactAugPairNorm k 1 f A g z := by
  let K := compactAugPairDensity k f A g z
  let Q := poleTensor N (fun r ↦ z.1.1 (e (.inr r))) (fun r ↦ z.1.2 (e (.inr r)))
  have hq := norm_scaled_pole_tensor hN (fun r ↦ z.1.1 (e (.inr r))) (fun r ↦ z.1.2 (e (.inr r)))
  change ‖(Real.log N : ℂ)^n * Q‖ ≤ _ at hq
  have hid : (Real.log N : ℂ)^n * K * Q = K * ((Real.log N : ℂ)^n * Q) := by ring
  change ‖(Real.log N : ℂ)^n * K * Q‖ ≤ _
  rw [hid,norm_mul]
  calc
    _ ≤ ‖K‖ * (compactFrequencyWeight k 1 z.1.1 * compactFrequencyWeight k 1 z.1.2) :=
      mul_le_mul_of_nonneg_left (hq.trans (compact_retained_weight e z.1.1 z.1.2)) (norm_nonneg _)
    _ ≤ _ := compact_aug_pair_norm_weight k f A g z
#print axioms compact_retained_weight
#print axioms compact_aug_pair_norm_weight
#print axioms compact_pole_density_norm_le
end
end Erdos287.CompactPole
