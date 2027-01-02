import CompactPengCappedEuler
import CompactPengEulerScalarJoin
import CompactPengAugmentedHighFrequency
import Mathlib.Tactic
open MeasureTheory Set Filter
namespace Erdos287.CompactPole
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

abbrev CompactAugCoord (k:ℕ):= ((Fin k→ℝ)×(Fin k→ℝ))×(ℝ×ℝ)
def compactAugPairDensity (k:ℕ) (f:Fin k→Fin k→ℝ→ℂ)
    (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ) (z:CompactAugCoord k) : ℂ :=
  compactTensorDensity k f A z.1.1*compactTensorDensity k f A z.1.2*g z.2.1*g z.2.2

theorem compact_aug_density_norm (k:ℕ) (f:Fin k→Fin k→ℝ→ℂ)
    (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ) (z:CompactAugCoord k) :
    ‖compactAugPairDensity k f A g z‖=compactAugPairNorm k 0 f A g z:=by
  unfold compactAugPairDensity compactAugPairNorm compactTensorNorm compactFrequencyWeight compactAuxNorm
  simp only [norm_mul,pow_zero,Finset.prod_const_one,mul_one]
  ring

theorem compact_actual_capped_tail {k n W:ℕ} (m:ℕ) (hn:n≤k) (hk:26≤k) (hm:60*k+60≤m)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ)
    (hf:∀ i j,Continuous (f i j))
    (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3))
    (hg:Continuous g) (hb:∀ s,4*((1+|s|)^m*‖g s‖)≤(2:ℝ)^(k^3))
    (N P:ℝ) (hN:1<N) (hv:2≤Real.log N) (hP:0<P)
    (hPinv:P⁻¹≤(2+Real.log N)^4) (F:ℂ) (hF:‖F‖≤1)
    (y:ℕ) (i j:Fin k) (s t:CompactAugCoord k→Fin k→ℝ)
    (hMeas:AEStronglyMeasurable (fun z=>∏' p:OutsidePrime W,∑ a:PrimeState k,
          markedCappedStateWeight N y i j p a (s z) (t z))) :
    let E:=fun z=>((P:ℂ)⁻¹*F^n*(((Real.log N):ℂ)^n))*compactAugPairDensity k f A g z*
      (∏' p:OutsidePrime W,∑ a:PrimeState k,markedCappedStateWeight N y i j p a (s z) (t z))
    (∫ z in compactAugHighFrequency k ((Real.log N)^(1/3:ℝ)), ‖E z‖)≤
      (2:ℝ)^(k^5+2*k^3+12*k+4)*(Real.log N)⁻¹ := by
  let v:=Real.log N
  let C:=v^k*(1+v)^(12*k)*(2+v)^4
  let E:=fun z:CompactAugCoord k=>((P:ℂ)⁻¹*F^n*((v:ℂ)^n))*compactAugPairDensity k f A g z*
    (∏' p:OutsidePrime W,∑ a:PrimeState k,markedCappedStateWeight N y i j p a (s z) (t z))
  have hK:Continuous (compactAugPairDensity k f A g):=by
    unfold compactAugPairDensity compactTensorDensity
    have hC:Continuous (fun z:Fin k→ℝ=>∑ a∈A,∏ i,f i (a i) (z i)):=by
      apply continuous_finsetSum;intro a _
      apply continuous_finsetProd;intro i _
      exact (hf i (a i)).comp (continuous_apply i)
    exact (((hC.comp (continuous_fst.comp continuous_fst)).mul (hC.comp (continuous_snd.comp continuous_fst))).mul (hg.comp (continuous_fst.comp continuous_snd))).mul (hg.comp (continuous_snd.comp continuous_snd))
  have hp:∀ z,‖E z‖≤C*compactAugPairNorm k 0 f A g z:=by
    intro z
    have hEuler:=compact_actual_capped_euler_bound (W:=W) hN (by linarith : 1≤Real.log N) y i j (s z) (t z)
    have hpoint:=compact_normalized_euler_bound k n hn v P F (compactAugPairDensity k f A g z) _
      (by linarith [hv]) hP hPinv hF hEuler
    rw [compact_aug_density_norm] at hpoint
    exact hpoint
  have hI:Integrable E:=by
    have hbase:Integrable (compactAugPairNorm k 0 f A g):=
      (compact_aug_pair_integral k 0 m f A g hk (by omega) hf h hg hb).1
    apply (hbase.const_mul C).mono'
    · exact (continuous_const.mul hK).aestronglyMeasurable.mul hMeas
    · exact Eventually.of_forall hp
  exact compact_augmented_high_frequency k m f A g hk hm hf h hg hb v hv E hI hp

#print axioms compact_aug_density_norm
#print axioms compact_actual_capped_tail
end
end Erdos287.CompactPole
