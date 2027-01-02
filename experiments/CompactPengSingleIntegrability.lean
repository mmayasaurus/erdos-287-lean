import CompactPengSingleIntegrands
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.BFMCoefficients
set_option maxHeartbeats 1500000
theorem compact_single_pole_integrable {k n:ℕ} (e:(Fin 1⊕Fin n)≃Fin k) (m:ℕ) (hk:26≤k) (hm:3≤m)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k))
    (hf:∀ i j,Continuous (f i j)) (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3))
    {N:ℝ} (hN:1<N):Integrable (compactSinglePoleIntegrand e N f A):=by
  have hW:=(compact_weighted_pair_integral k 1 m f A hk (by omega) hf h).1
  have hcn:=compact_zero_tensor_continuous f A hf
  have hQ:Continuous (fun z:(Fin k→ℝ)×(Fin k→ℝ)=>poleTensor N (fun r=>z.1 (e (.inr r))) (fun r=>z.2 (e (.inr r)))):=by
    let P : ((Fin k→ℝ)×(Fin k→ℝ))→((Fin n→ℝ)×(Fin n→ℝ)):=fun z=>(fun r=>z.1 (e (.inr r)),fun r=>z.2 (e (.inr r)))
    have hs:Continuous (fun z:((Fin k→ℝ)×(Fin k→ℝ))=>fun r:Fin n=>z.1 (e (.inr r))):=continuous_pi fun r=>(continuous_apply _).comp continuous_fst
    have ht:Continuous (fun z:((Fin k→ℝ)×(Fin k→ℝ))=>fun r:Fin n=>z.2 (e (.inr r))):=continuous_pi fun r=>(continuous_apply _).comp continuous_snd
    have hP:Continuous P:=hs.prodMk ht
    have h:Continuous ((fun z:((Fin n→ℝ)×(Fin n→ℝ))=>poleTensor N z.1 z.2) ∘ P):=(compact_zero_pole_tensor_continuous (k:=n) hN).comp hP
    exact h
  have hL:Continuous (fun z:(Fin k→ℝ)×(Fin k→ℝ)=>compactZeroPair f A z):=by
    unfold compactZeroPair
    exact (hcn.comp continuous_fst).mul (hcn.comp continuous_snd)
  have hd:Continuous (compactSinglePoleIntegrand e N f A):=by
    unfold compactSinglePoleIntegrand
    exact (continuous_const.mul hL).mul hQ
  apply hW.mono' hd.aestronglyMeasurable
  exact Eventually.of_forall (compact_single_pole_pointwise e hN f A)

theorem compact_single_euler_integrable {k n U D:ℕ} (e:(Fin 1⊕Fin n)≃Fin k) (m:ℕ) (hk:26≤k) (hm:2≤m)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k))
    (hf:∀ i j,Continuous (f i j)) (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3))
    {N:ℝ} (hN:1<N) (hv:1≤Real.log N) (hFrozen:‖frozenPrimeProduct U D‖≤1):
    Integrable (compactSingleEulerIntegrand e U D N f A):=by
  let C:=(Real.log N)^k*(1+Real.log N)^(12*k)*(2+Real.log N)^4
  have hW:=(compact_weighted_pair_integral k 0 m f A hk (by omega) hf h).1
  have hcn:=compact_zero_tensor_continuous f A hf
  apply (hW.const_mul C).mono'
  · have hL:Continuous (fun z:(Fin k→ℝ)×(Fin k→ℝ)=>compactZeroPair f A z):=by
      unfold compactZeroPair
      exact (hcn.comp continuous_fst).mul (hcn.comp continuous_snd)
    unfold compactSingleEulerIntegrand
    exact ((continuous_const.mul hL).aestronglyMeasurable).mul
        (compact_single_euler_measurable (U:=U) (D:=D) (k:=k) hN (e (.inl 0))).aestronglyMeasurable
  · exact Eventually.of_forall (compact_single_euler_pointwise e hN hv hFrozen f A)
#print axioms compact_single_pole_integrable
#print axioms compact_single_euler_integrable
end
end Erdos287.CompactPole
