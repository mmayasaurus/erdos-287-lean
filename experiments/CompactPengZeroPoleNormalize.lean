import CompactPengZeroGramCombine
import CompactPengZeroIntegrands
import CompactPengNormalizedPoleIdentity
namespace Erdos287.CompactPole
noncomputable section
open Erdos287.ZeroMomentMellin
set_option maxHeartbeats 500000

theorem compact_zero_pole_normalize {k:ℕ} {N:ℝ} (hN:1<N)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (z:(Fin k→ℝ)×(Fin k→ℝ)):
    compactZeroPoleIntegrand N f A z=
      compactTensorDensity k f A z.1*compactTensorDensity k f A z.2*
      (∏ i:Fin k,compactFrequency (z.1 i)*compactFrequency (z.2 i)/(compactFrequency (z.1 i)+compactFrequency (z.2 i))) :=by
  unfold compactZeroPoleIntegrand compactZeroPair
  rw [show (Real.log N:ℂ)^k*(compactTensorDensity k f A z.1*compactTensorDensity k f A z.2)*poleTensor N z.1 z.2=
    compactTensorDensity k f A z.1*compactTensorDensity k f A z.2*((Real.log N:ℂ)^k*poleTensor N z.1 z.2) by ring,compact_normalized_pole_tensor hN]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold compactFrequency
  congr 1 <;> ring
#print axioms compact_zero_pole_normalize
end
end Erdos287.CompactPole
