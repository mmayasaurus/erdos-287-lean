import CompactPengSingleIntegrability
import CompactPengSingleDifference
import CompactPengJointPoleIntegrable
import CompactPengSmallJointEulerJoin
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.EulerFactors
set_option maxHeartbeats 1500000

theorem compact_single_integral_error {k n U D:ℕ} (e:(Fin 1⊕Fin n)≃Fin k) (hn:1≤n) (m:ℕ) (hk:26≤k) (hm:60*k+60≤m)
    (hU:100*k^2≤U) (hUlog:6≤Real.log U) (hD:0<D)
    {N:ℝ} (hN:1<N) (hv:4096≤Real.log N)
    (hsmallZ:100*(k:ℝ)*(Real.log N)^(-(2/3:ℝ))≤1)
    (hsmallP:16*(k:ℝ)*(2*Real.log U+Real.log D)*(Real.log N)^(-(2/3:ℝ))≤1)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k))
    (hf:∀ i j,Continuous (f i j))
    (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3))
    (hFrozen:‖frozenPrimeProduct U D‖≤1):
    ‖(∫ z,compactSingleEulerIntegrand e U D N f A z)-∫ z,compactSinglePoleIntegrand e N f A z‖≤
      1000*(k:ℝ)^2*((U:ℝ)⁻¹+(1+Real.log U+Real.log D)*(Real.log N)^(-(2/3:ℝ)))*(2:ℝ)^(k^5)+
      ((2:ℝ)^(k^5+12*k+4)+(2:ℝ)^(k^5))*(Real.log N)⁻¹:=by
  let v:=Real.log N
  let H:=v^(1/3:ℝ)
  let E:=1000*(k:ℝ)^2*((U:ℝ)⁻¹+(1+Real.log U+Real.log D)*v^(-(2/3:ℝ)))
  let C:=v^k*(1+v)^(12*k)*(2+v)^4
  let W (r:ℕ) (z:((Fin k→ℝ)×(Fin k→ℝ))):ℝ:=compactTensorNorm k r f A z.1*compactTensorNorm k r f A z.2
  have hW0(r:ℕ)(z:((Fin k→ℝ)×(Fin k→ℝ))):0≤W r z:=by unfold W compactTensorNorm compactFrequencyWeight;positivity
  have hH:0≤H:=by dsimp [H,v];positivity
  have hE:0≤E:=by
    have hDlog:=Real.log_natCast_nonneg D
    dsimp [E,v];positivity
  have hW1:=compact_weighted_pair_integral k 1 m f A hk (by omega) hf h
  have hWzero:=compact_weighted_pair_integral k 0 m f A hk (by omega) hf h
  have hC:0≤C:=by dsimp [C,v];positivity
  have hev:1≤v:=by dsimp [v];linarith
  have hpole:=compact_single_pole_integrable e m hk (by omega) f A hf h hN
  have heuler:=compact_single_euler_integrable (U:=U) (D:=D) e m hk (by omega) f A hf h hN hev hFrozen
  have hlow(z:((Fin k→ℝ)×(Fin k→ℝ)))(hz:z∉compactHighFrequency k H):
      ‖compactSingleEulerIntegrand e U D N f A z-compactSinglePoleIntegrand e N f A z‖≤E*W 1 z:=by
    have hfreqs(i:Fin k):|z.1 i|≤H:=le_of_not_gt fun hi=>hz ⟨i,Or.inl hi⟩
    have hfreqt(i:Fin k):|z.2 i|≤H:=le_of_not_gt fun hi=>hz ⟨i,Or.inr hi⟩
    have hnk:n≤k:=retained_dimension_le e
    have hnr:(n:ℝ)≤k:=by exact_mod_cast hnk
    have hUn:100*n^2≤U:=(by gcongr : 100*n^2≤100*k^2).trans hU
    have hZ:100*(n:ℝ)*(Real.log N)^(-(2/3:ℝ))≤1:=by
      calc _≤100*(k:ℝ)*(Real.log N)^(-(2/3:ℝ)):=by gcongr
           _≤1:=hsmallZ
    have hP:16*(n:ℝ)*(2*Real.log U+Real.log D)*(Real.log N)^(-(2/3:ℝ))≤1:=by
      have hL:0≤2*Real.log U+Real.log D:=by linarith [Real.log_natCast_nonneg D]
      calc _≤16*(k:ℝ)*(2*Real.log U+Real.log D)*(Real.log N)^(-(2/3:ℝ)):=by gcongr
           _≤1:=hsmallP
    have hb:=low_frequency_totientEuler_relative_error hn hUn hUlog hD hN hv (fun r=>z.1 (e (.inr r))) (fun r=>z.2 (e (.inr r))) (fun r=>hfreqs _) (fun r=>hfreqt _) hZ hP
    rw [←compact_single_euler_eq (U:=U) (D:=D) e N z.1 z.2] at hb
    have hb':‖compactSingleEuler (U:=U) (D:=D) N (e (.inl 0)) z.1 z.2/frozenPoleModel U D N (fun r=>z.1 (e (.inr r))) (fun r=>z.2 (e (.inr r)))-1‖≤E:=by
      apply hb.trans
      unfold E v
      have hL:0≤1+Real.log U+Real.log D:=by linarith [Real.log_natCast_nonneg D]
      gcongr
    have hpoint:=compact_single_normalized_difference e hN z.1 z.2 (compactZeroPair f A z) hE hb'
    rw [compact_zero_pair_norm_weight] at hpoint
    exact hpoint
  have htail0:=compact_weighted_pair_tail k 0 (m-2) m f A hk (by omega) hf h H hH
  have htail1:=compact_weighted_pair_tail k 1 3 m f A hk (by omega) hf h H hH
  have hhighE:(∫ z in compactHighFrequency k H,‖compactSingleEulerIntegrand e U D N f A z‖)≤(2:ℝ)^(k^5+12*k+4)*v⁻¹:=by
    calc
      _≤∫ z in compactHighFrequency k H,C*W 0 z:=
        setIntegral_mono_on heuler.norm.integrableOn (hWzero.1.const_mul C).integrableOn
          (compact_highFrequency_measurable k H) (fun z _=>compact_single_euler_pointwise e hN hev hFrozen f A z)
      _=C*∫ z in compactHighFrequency k H,W 0 z:=integral_const_mul _ _
      _≤C*((2:ℝ)^(k^5)/(1+H)^(m-2)):=mul_le_mul_of_nonneg_left htail0 hC
      _=(2:ℝ)^(k^5)*(C/(1+H)^(m-2)):=by ring
      _≤(2:ℝ)^(k^5)*((2:ℝ)^(12*k+4)*v⁻¹):=
        mul_le_mul_of_nonneg_left (compact_small_joint_frequency_decay k m hm v (by linarith [hev,hv])) (by positivity)
      _=_:=by rw [show k^5+12*k+4=k^5+(12*k+4) by omega,pow_add];ring
  have hhighP:(∫ z in compactHighFrequency k H,‖compactSinglePoleIntegrand e N f A z‖)≤(2:ℝ)^(k^5)*v⁻¹:=by
    have hv0:0<v:=by linarith
    have hpow:H^3=v:=by dsimp [H];rw [←Real.rpow_mul_natCast hv0.le];norm_num
    have hden:v≤(1+H)^3:=by rw [←hpow];gcongr;linarith
    calc
      _≤∫ z in compactHighFrequency k H,W 1 z:=
        setIntegral_mono_on hpole.norm.integrableOn hW1.1.integrableOn (compact_highFrequency_measurable k H)
          (fun z _=>compact_single_pole_pointwise e hN f A z)
      _≤(2:ℝ)^(k^5)/(1+H)^3:=htail1
      _≤_:=by rw [←div_eq_mul_inv];exact div_le_div_of_nonneg_left (by positivity) hv0 hden
  have hj:=compact_integrated_error (compactSingleEulerIntegrand e U D N f A) (compactSinglePoleIntegrand e N f A) (W 1) (compactHighFrequency k H)
    heuler hpole hW1.1 (compact_highFrequency_measurable k H) hE (hW0 1) hlow hW1.2 hhighE hhighP
  convert hj using 1 <;> dsimp [E,v] <;> ring
#print axioms compact_single_integral_error
end
end Erdos287.CompactPole
