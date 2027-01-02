import CompactPengZeroEulerBounds
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.EulerFactors
set_option maxHeartbeats 1000000

def compactZeroPair {k:ℕ} (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (z:(Fin k→ℝ)×(Fin k→ℝ)):ℂ:=
  compactTensorDensity k f A z.1*compactTensorDensity k f A z.2
def compactZeroEulerIntegrand {k:ℕ} (U D:ℕ) (N:ℝ) (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (z:(Fin k→ℝ)×(Fin k→ℝ)):ℂ:=
  (frozenPrimeProduct U D^k*(Real.log N:ℂ)^k)*compactZeroPair f A z*compactZeroEuler (U:=U) (D:=D) N z.1 z.2
def compactZeroPoleIntegrand {k:ℕ} (N:ℝ) (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (z:(Fin k→ℝ)×(Fin k→ℝ)):ℂ:=
  (Real.log N:ℂ)^k*compactZeroPair f A z*poleTensor N z.1 z.2

theorem compact_zero_pair_norm_weight {k:ℕ} (r:ℕ) (f:Fin k→Fin k→ℝ→ℂ)
    (A:Finset (Fin k→Fin k)) (z:(Fin k→ℝ)×(Fin k→ℝ)):
    ‖compactZeroPair f A z‖*(compactFrequencyWeight k r z.1*compactFrequencyWeight k r z.2)=
      compactTensorNorm k r f A z.1*compactTensorNorm k r f A z.2:=by
  unfold compactZeroPair compactTensorNorm
  rw [norm_mul]
  ring

theorem compact_zero_pole_pointwise {k:ℕ} {N:ℝ} (hN:1<N)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (z:(Fin k→ℝ)×(Fin k→ℝ)):
    ‖compactZeroPoleIntegrand N f A z‖≤compactTensorNorm k 1 f A z.1*compactTensorNorm k 1 f A z.2:=by
  have hq:=norm_scaled_pole_tensor hN z.1 z.2
  have hqw:(∏ i,(1+|z.1 i|)*(1+|z.2 i|))=compactFrequencyWeight k 1 z.1*compactFrequencyWeight k 1 z.2:=by
    unfold compactFrequencyWeight
    simp only [pow_one,Finset.prod_mul_distrib]
  rw [hqw] at hq
  unfold compactZeroPoleIntegrand
  rw [show (Real.log N:ℂ)^k*compactZeroPair f A z*poleTensor N z.1 z.2=
    compactZeroPair f A z*((Real.log N:ℂ)^k*poleTensor N z.1 z.2) by ring,norm_mul]
  exact (mul_le_mul_of_nonneg_left hq (norm_nonneg _)).trans_eq (compact_zero_pair_norm_weight 1 f A z)

theorem compact_zero_euler_pointwise {k U D:ℕ} {N:ℝ} (hN:1<N) (hv:1≤Real.log N)
    (hF:‖frozenPrimeProduct U D‖≤1)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (z:(Fin k→ℝ)×(Fin k→ℝ)):
    ‖compactZeroEulerIntegrand U D N f A z‖≤
      ((Real.log N)^k*(1+Real.log N)^(12*k)*(2+Real.log N)^4)*
        (compactTensorNorm k 0 f A z.1*compactTensorNorm k 0 f A z.2):=by
  have hE:=compact_zero_euler_bound (U:=U) (D:=D) hN hv z.1 z.2
  have h:=compact_normalized_euler_bound k k le_rfl (Real.log N) 1 (frozenPrimeProduct U D)
    (compactZeroPair f A z) (compactZeroEuler (U:=U) (D:=D) N z.1 z.2) hv (by norm_num) (by
      have h:1≤2+Real.log N:=by linarith
      simpa using one_le_pow₀ h (n:=4)) hF hE
  simp only [Complex.ofReal_one,inv_one,one_mul] at h
  unfold compactZeroEulerIntegrand
  apply h.trans
  have hh:=compact_zero_pair_norm_weight 0 f A z
  simp [compactFrequencyWeight] at hh
  rw [hh]
#print axioms compact_zero_pair_norm_weight
#print axioms compact_zero_pole_pointwise
#print axioms compact_zero_euler_pointwise
end
end Erdos287.CompactPole
