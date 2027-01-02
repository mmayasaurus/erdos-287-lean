import CompactPengTensorTail
import CompactPengSmallProfileWeighted
import Mathlib.Tactic
open MeasureTheory Set Filter
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 100000

def compactAuxNorm (r:ℕ) (g:ℝ→ℂ) (s:ℝ) := ‖g s‖*(1+|s|)^r

def compactAugPairNorm (k r:ℕ) (f:Fin k→Fin k→ℝ→ℂ)
    (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ)
    (z:((Fin k→ℝ)×(Fin k→ℝ))×(ℝ×ℝ)) : ℝ :=
  (compactTensorNorm k r f A z.1.1*compactTensorNorm k r f A z.1.2)*
    (compactAuxNorm r g z.2.1*compactAuxNorm r g z.2.2)

def compactAugHighFrequency (k:ℕ) (H:ℝ) :
    Set (((Fin k→ℝ)×(Fin k→ℝ))×(ℝ×ℝ)) :=
  {z | z.1∈compactHighFrequency k H ∨ H < |z.2.1| ∨ H < |z.2.2|}

theorem compact_aug_high_measurable (k:ℕ) (H:ℝ) :
    MeasurableSet (compactAugHighFrequency k H) := by
  unfold compactAugHighFrequency
  simp_rw [ofPred_or]
  exact ((compact_highFrequency_measurable k H).preimage measurable_fst).union
    ((measurableSet_lt measurable_const (by fun_prop)).union
      (measurableSet_lt measurable_const (by fun_prop)))

theorem compact_pair_product_integral {X:Type*} [MeasureSpace X] [SigmaFinite (volume:Measure X)]
    (F:X→ℝ) (G:ℝ→ℝ) (C D:ℝ)
    (hF:Integrable F (volume:Measure X)) (hG:Integrable G)
    (hF0:∀ x,0≤F x) (hG0:∀ x,0≤G x)
    (hFb:(∫ x,F x)≤C) (hGb:(∫ x,G x)≤D)
    (hC:0≤C) (hD:0≤D) :
    Integrable (fun z:X×(ℝ×ℝ)=>F z.1*(G z.2.1*G z.2.2)) ∧
      (∫ z:X×(ℝ×ℝ),F z.1*(G z.2.1*G z.2.2))≤C*(D*D) := by
  have hG2:Integrable (fun z:ℝ×ℝ=>G z.1*G z.2):=hG.mul_prod hG
  refine ⟨hF.mul_prod hG2,?_⟩
  change (∫ z:X×(ℝ×ℝ), F z.1*(G z.2.1*G z.2.2) ∂((volume:Measure X).prod ((volume:Measure ℝ).prod volume)))≤_
  rw [integral_prod_mul F (fun z:ℝ×ℝ=>G z.1*G z.2),integral_prod_mul G G]
  exact mul_le_mul hFb (mul_le_mul hGb hGb (integral_nonneg hG0) hD)
    (mul_nonneg (integral_nonneg hG0) (integral_nonneg hG0)) hC

theorem compact_aug_pair_integral (k r m:ℕ)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ)
    (hk:26≤k) (hr:r+2≤m) (hf:∀ i j,Continuous (f i j))
    (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3))
    (hg:Continuous g) (hb:∀ s,4*((1+|s|)^m*‖g s‖)≤(2:ℝ)^(k^3)) :
    Integrable (compactAugPairNorm k r f A g) ∧
      (∫ z,compactAugPairNorm k r f A g z)≤(2:ℝ)^(k^5+2*k^3) := by
  have hb':∀ s,(1+|s|)^m*‖g s‖≤(2:ℝ)^(k^3)/4:=fun s=>by linarith [hb s]
  obtain ⟨hgi,hgb⟩:=compact_weighted_integral g r m ((2:ℝ)^(k^3)/4) hg (by positivity) hr hb'
  have hgb': (∫ s,compactAuxNorm r g s)≤(2:ℝ)^(k^3):=by
    change (∫ s,‖g s‖*(1+|s|)^r)≤_
    linarith
  obtain ⟨hi,hFb⟩:=compact_weighted_pair_integral k r m f A hk hr hf h
  let F:((Fin k→ℝ)×(Fin k→ℝ))→ℝ := fun z=>compactTensorNorm k r f A z.1*compactTensorNorm k r f A z.2
  let G:ℝ→ℝ := compactAuxNorm r g
  have hF0:∀ z,0≤F z:=by intro z;unfold F compactTensorNorm compactFrequencyWeight; positivity
  have hG0:∀ z,0≤G z:=by intro z;unfold G compactAuxNorm; positivity
  have hprod := compact_pair_product_integral F G ((2:ℝ)^(k^5)) ((2:ℝ)^(k^3))
    hi hgi hF0 hG0 hFb hgb' (by positivity) (by positivity)
  refine ⟨hprod.1,hprod.2.trans ?_⟩
  rw [pow_add,show 2*k^3=k^3+k^3 by ring,pow_add]



#print axioms compact_aug_pair_integral
end
end Erdos287.CompactPole
