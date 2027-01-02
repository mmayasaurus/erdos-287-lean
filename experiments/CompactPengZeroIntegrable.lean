import CompactPengZeroIntegrands
import CompactPengJointPoleIntegrable
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.BFMCoefficients
set_option maxHeartbeats 1000000

theorem compact_zero_tensor_continuous {k:ℕ} (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k))
    (hf:∀ i j,Continuous (f i j)):Continuous (compactTensorDensity k f A):=by
  unfold compactTensorDensity
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetProd
  intro i _
  exact (hf i (j i)).comp (continuous_apply i)

theorem compact_zero_pole_tensor_continuous {k:ℕ} {N:ℝ} (hN:1<N):
    Continuous (fun z:((Fin k→ℝ)×(Fin k→ℝ))=>poleTensor N z.1 z.2):=by
  unfold poleTensor
  apply continuous_finsetProd
  intro i _
  let P:((Fin k→ℝ)×(Fin k→ℝ))→ℝ×ℝ:=fun z=>(z.1 i,z.2 i)
  have hPl:Continuous (fun z:((Fin k→ℝ)×(Fin k→ℝ))=>z.1 i):=(continuous_apply i).comp continuous_fst
  have hPr:Continuous (fun z:((Fin k→ℝ)×(Fin k→ℝ))=>z.2 i):=(continuous_apply i).comp continuous_snd
  have hP:Continuous P:=hPl.prodMk hPr
  change Continuous ((fun z:ℝ×ℝ=>ZetaApprox.coordinatePoleFactor (mellinShift N z.1) (mellinShift N z.2))∘P)
  exact (compact_pole_coordinate_continuous hN).comp hP

theorem compact_zero_pole_integrable {k:ℕ} (m:ℕ) (hk:26≤k) (hm:3≤m)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k))
    (hf:∀ i j,Continuous (f i j)) (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3))
    {N:ℝ} (hN:1<N):Integrable (compactZeroPoleIntegrand N f A):=by
  have hW:=(compact_weighted_pair_integral k 1 m f A hk (by omega) hf h).1
  have hcn:=compact_zero_tensor_continuous f A hf
  have hQ:=compact_zero_pole_tensor_continuous (k:=k) hN
  have hd:Continuous (compactZeroPoleIntegrand N f A):=by
    unfold compactZeroPoleIntegrand compactZeroPair
    exact (continuous_const.mul ((hcn.comp continuous_fst).mul (hcn.comp continuous_snd))).mul hQ
  apply hW.mono' hd.aestronglyMeasurable
  exact Eventually.of_forall (compact_zero_pole_pointwise hN f A)

theorem compact_zero_euler_integrable {k U D:ℕ} (m:ℕ) (hk:26≤k) (hm:2≤m)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k))
    (hf:∀ i j,Continuous (f i j)) (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3))
    {N:ℝ} (hN:1<N) (hv:1≤Real.log N) (hFrozen:‖frozenPrimeProduct U D‖≤1):
    Integrable (compactZeroEulerIntegrand U D N f A):=by
  let C:=(Real.log N)^k*(1+Real.log N)^(12*k)*(2+Real.log N)^4
  have hW:=(compact_weighted_pair_integral k 0 m f A hk (by omega) hf h).1
  have hcn:=compact_zero_tensor_continuous f A hf
  apply (hW.const_mul C).mono'
  · unfold compactZeroEulerIntegrand compactZeroPair
    exact ((continuous_const.mul ((hcn.comp continuous_fst).mul (hcn.comp continuous_snd))).aestronglyMeasurable).mul
        (compact_zero_euler_measurable (U:=U) (D:=D) (k:=k) hN).aestronglyMeasurable
  · exact Eventually.of_forall (compact_zero_euler_pointwise hN hv hFrozen f A)
#print axioms compact_zero_pole_integrable
#print axioms compact_zero_euler_integrable
end
end Erdos287.CompactPole
