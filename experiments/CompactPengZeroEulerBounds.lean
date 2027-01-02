import CompactPengZeroStateIntegral
import CompactPengIntegratedError
import CompactPengTensorTail
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.EulerFactors
set_option maxHeartbeats 1000000

theorem compact_zero_euler_bound {k U D:ℕ} {N:ℝ} (hN:1<N) (hv:1≤Real.log N) (s t:Fin k→ℝ):
    ‖compactZeroEuler (U:=U) (D:=D) N s t‖≤(1+Real.log N)^(12*k):=by
  let W:=preSieveModulus U D
  let w:=fun (p:OutsidePrime W) v=>stateWeight N p v s t
  have hs:Summable (decorationProduct w):=compact_zero_state_summable hN s t
  rw [compact_zero_euler_expansion hN]
  apply compact_actual_tuple_euler_bound k (Real.log N) _ (decorationProduct w) assemble hv hs.norm assemble_injective _ rfl
  intro a
  exact (compact_zero_state_norm_le_totient N a s t).trans (totientStateWeight_products_norm_le hN a s t)
theorem compact_zero_euler_measurable {k U D:ℕ} {N:ℝ} (hN:1<N):
    Measurable (fun z:((Fin k→ℝ)×(Fin k→ℝ))=>compactZeroEuler (U:=U) (D:=D) N z.1 z.2):=by
  simp_rw [compact_zero_euler_expansion hN]
  letI : Countable (PrimeDecoration k (preSieveModulus U D)):=Function.Injective.countable assemble_injective
  apply Measurable.tsum
  intro a
  unfold decorationProduct
  exact (continuous_finsetProd _ fun (p:OutsidePrime (preSieveModulus U D)) _=>compact_zero_state_continuous N p (a p)).measurable

theorem compact_zero_normalized_difference {k U D:ℕ} {N:ℝ} (hN:1<N)
    (s t:Fin k→ℝ) (K:ℂ) {E:ℝ} (hE:0≤E)
    (he:‖compactZeroEuler (U:=U) (D:=D) N s t/frozenPoleModel U D N s t-1‖≤E):
    ‖(frozenPrimeProduct U D^k*(Real.log N:ℂ)^k)*K*compactZeroEuler (U:=U) (D:=D) N s t-
      (Real.log N:ℂ)^k*K*poleTensor N s t‖≤
      E*(‖K‖*(compactFrequencyWeight k 1 s*compactFrequencyWeight k 1 t)):=by
  let F:=frozenPrimeProduct U D
  let v:ℂ:=Real.log N
  let Q:=poleTensor N s t
  let L:=compactZeroEuler (U:=U) (D:=D) N s t
  have hF:F^k≠0:=pow_ne_zero _ (frozenPrimeProduct_ne_zero U D)
  have hQ:Q≠0:=poleTensor_ne_zero hN _ _
  change ‖L/(Q/F^k)-1‖≤E at he
  have hid:(F^k*v^k)*K*L-v^k*K*Q=(v^k*Q*K)*(L/(Q/F^k)-1):=by field_simp
  change ‖(F^k*v^k)*K*L-v^k*K*Q‖≤_
  rw [hid,norm_mul,norm_mul]
  have hq:=norm_scaled_pole_tensor hN s t
  change ‖v^k*Q‖≤_ at hq
  have hqw:(∏ i,(1+|s i|)*(1+|t i|))=compactFrequencyWeight k 1 s*compactFrequencyWeight k 1 t:=by
    unfold compactFrequencyWeight
    simp only [pow_one,Finset.prod_mul_distrib]
  rw [hqw] at hq
  calc
    _≤((compactFrequencyWeight k 1 s*compactFrequencyWeight k 1 t)*‖K‖)*E:=
      mul_le_mul (mul_le_mul_of_nonneg_right hq (norm_nonneg K)) he (norm_nonneg _) (by unfold compactFrequencyWeight;positivity)
    _=_:=by ring
#print axioms compact_zero_euler_bound
#print axioms compact_zero_euler_measurable
#print axioms compact_zero_normalized_difference
end
end Erdos287.CompactPole
