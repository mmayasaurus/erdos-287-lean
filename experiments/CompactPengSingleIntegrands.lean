import CompactPengSingleEuler
import CompactPengZeroIntegrable
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.EulerFactors
set_option maxHeartbeats 1500000
def compactSingleEulerIntegrand {k n:ℕ} (e:(Fin 1⊕Fin n)≃Fin k) (U D:ℕ) (N:ℝ)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (z:(Fin k→ℝ)×(Fin k→ℝ)):ℂ:=
  (frozenPrimeProduct U D^n*(Real.log N:ℂ)^n)*compactZeroPair f A z*compactSingleEuler (U:=U) (D:=D) N (e (.inl 0)) z.1 z.2
def compactSinglePoleIntegrand {k n:ℕ} (e:(Fin 1⊕Fin n)≃Fin k) (N:ℝ)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (z:(Fin k→ℝ)×(Fin k→ℝ)):ℂ:=
  (Real.log N:ℂ)^n*compactZeroPair f A z*poleTensor N (fun r=>z.1 (e (.inr r))) (fun r=>z.2 (e (.inr r)))

theorem compact_single_weight_le {k n:ℕ} (e:(Fin 1⊕Fin n)≃Fin k) (s t:Fin k→ℝ):
    (∏ r:Fin n,(1+|s (e (.inr r))|)*(1+|t (e (.inr r))|)) ≤
      compactFrequencyWeight k 1 s*compactFrequencyWeight k 1 t:=by
  unfold compactFrequencyWeight
  simp only [pow_one,←Finset.prod_mul_distrib]
  rw [←e.prod_comp,Fintype.prod_sum_type]
  apply le_mul_of_one_le_left (by positivity)
  simp only [Fin.prod_univ_one]
  nlinarith [abs_nonneg (s (e (.inl 0))),abs_nonneg (t (e (.inl 0))),mul_nonneg (abs_nonneg (s (e (.inl 0)))) (abs_nonneg (t (e (.inl 0))))]

theorem compact_single_pole_pointwise {k n:ℕ} (e:(Fin 1⊕Fin n)≃Fin k) {N:ℝ} (hN:1<N)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (z:(Fin k→ℝ)×(Fin k→ℝ)):
    ‖compactSinglePoleIntegrand e N f A z‖≤compactTensorNorm k 1 f A z.1*compactTensorNorm k 1 f A z.2:=by
  have hq:=norm_scaled_pole_tensor hN (fun r=>z.1 (e (.inr r))) (fun r=>z.2 (e (.inr r)))
  have hq':‖(Real.log N:ℂ)^n*poleTensor N (fun r=>z.1 (e (.inr r))) (fun r=>z.2 (e (.inr r)))‖≤
      compactFrequencyWeight k 1 z.1*compactFrequencyWeight k 1 z.2:=hq.trans (compact_single_weight_le e _ _)
  unfold compactSinglePoleIntegrand
  rw [show (Real.log N:ℂ)^n*compactZeroPair f A z*poleTensor N (fun r=>z.1 (e (.inr r))) (fun r=>z.2 (e (.inr r)))=
    compactZeroPair f A z*((Real.log N:ℂ)^n*poleTensor N (fun r=>z.1 (e (.inr r))) (fun r=>z.2 (e (.inr r)))) by ring,norm_mul]
  exact (mul_le_mul_of_nonneg_left hq' (norm_nonneg _)).trans_eq (compact_zero_pair_norm_weight 1 f A z)

theorem compact_single_euler_pointwise {k n U D:ℕ} (e:(Fin 1⊕Fin n)≃Fin k) {N:ℝ} (hN:1<N) (hv:1≤Real.log N)
    (hF:‖frozenPrimeProduct U D‖≤1)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (z:(Fin k→ℝ)×(Fin k→ℝ)):
    ‖compactSingleEulerIntegrand e U D N f A z‖≤
      ((Real.log N)^k*(1+Real.log N)^(12*k)*(2+Real.log N)^4)*
        (compactTensorNorm k 0 f A z.1*compactTensorNorm k 0 f A z.2):=by
  have hE:=compact_single_euler_bound (U:=U) (D:=D) hN hv (e (.inl 0)) z.1 z.2
  have h:=compact_normalized_euler_bound k n (retained_dimension_le e) (Real.log N) 1 (frozenPrimeProduct U D)
    (compactZeroPair f A z) (compactSingleEuler (U:=U) (D:=D) N (e (.inl 0)) z.1 z.2) hv (by norm_num) (by
      have h:1≤2+Real.log N:=by linarith
      simpa using one_le_pow₀ h (n:=4)) hF hE
  simp only [Complex.ofReal_one,inv_one,one_mul] at h
  unfold compactSingleEulerIntegrand
  apply h.trans
  have hh:=compact_zero_pair_norm_weight 0 f A z
  simp [compactFrequencyWeight] at hh
  rw [hh]
#print axioms compact_single_weight_le
#print axioms compact_single_pole_pointwise
#print axioms compact_single_euler_pointwise
end
end Erdos287.CompactPole
