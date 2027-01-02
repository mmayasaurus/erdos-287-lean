import CompactPengAugmentedPairTail
import CompactPengAugmentedFrequency
import Mathlib.Tactic
open MeasureTheory Set Filter
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

/-- The combined high-frequency scalar and tail payment matches the
original small-joint coefficient, at any dimension satisfying the
stated derivative budget. The Euler pointwise bound is explicit. -/
theorem compact_augmented_high_frequency (k m:ℕ)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ)
    (hk:26≤k) (hm:60*k+60≤m) (hf:∀ i j,Continuous (f i j))
    (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3))
    (hg:Continuous g) (hb:∀ s,4*((1+|s|)^m*‖g s‖)≤(2:ℝ)^(k^3))
    (v:ℝ) (hv:2≤v)
    (E:((Fin k→ℝ)×(Fin k→ℝ))×(ℝ×ℝ)→ℂ)
    (hE:Integrable E)
    (hpoint:∀ z, ‖E z‖≤(v^k*(1+v)^(12*k)*(2+v)^4)*compactAugPairNorm k 0 f A g z) :
    (∫ z in compactAugHighFrequency k (v^(1/3:ℝ)), ‖E z‖)≤
      (2:ℝ)^(k^5+2*k^3+12*k+4)*v⁻¹ := by
  let H:=v^(1/3:ℝ)
  let C:=v^k*(1+v)^(12*k)*(2+v)^4
  have hH:0≤H:=by dsimp [H];positivity
  have hC:0≤C:=by dsimp [C];positivity
  have hq:0+(m-2)+2≤m:=by omega
  have hden:0<(1+H)^(m-2):=by positivity
  have hi:Integrable (compactAugPairNorm k 0 f A g):=
    (compact_aug_pair_integral k 0 m f A g hk (by omega) hf h hg hb).1
  calc
    _≤∫ z in compactAugHighFrequency k H,C*compactAugPairNorm k 0 f A g z:=
      setIntegral_mono_on hE.norm.integrableOn (hi.const_mul C).integrableOn
        (compact_aug_high_measurable k H) (fun z _=>hpoint z)
    _=C*∫ z in compactAugHighFrequency k H,compactAugPairNorm k 0 f A g z:=integral_const_mul _ _
    _≤C*((2:ℝ)^(k^5+2*k^3)/(1+H)^(m-2)):=
      mul_le_mul_of_nonneg_left (compact_aug_pair_tail k 0 (m-2) m f A g hk hq hf h hg hb H hH) hC
    _=(2:ℝ)^(k^5+2*k^3)*(C/(1+H)^(m-2)):=by ring
    _≤(2:ℝ)^(k^5+2*k^3)*((2:ℝ)^(12*k+4)*v⁻¹):=
      mul_le_mul_of_nonneg_left (compact_small_joint_frequency_decay k m hm v hv) (by positivity)
    _=_:=by rw [show k^5+2*k^3+12*k+4=(k^5+2*k^3)+(12*k+4) by omega,pow_add];ring

#print axioms compact_augmented_high_frequency
end
end Erdos287.CompactPole
