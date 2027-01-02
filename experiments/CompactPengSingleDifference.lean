import CompactPengSingleIntegrands
namespace Erdos287.CompactPole
noncomputable section
open Erdos287.ZeroMomentMellin Erdos287.EulerFactors
set_option maxHeartbeats 1000000
theorem compact_single_normalized_difference {k n U D:ℕ} (e:(Fin 1⊕Fin n)≃Fin k) {N:ℝ} (hN:1<N)
    (s t:Fin k→ℝ) (K:ℂ) {E:ℝ} (hE:0≤E)
    (he:‖compactSingleEuler (U:=U) (D:=D) N (e (.inl 0)) s t/frozenPoleModel U D N (fun r=>s (e (.inr r))) (fun r=>t (e (.inr r)))-1‖≤E):
    ‖(frozenPrimeProduct U D^n*(Real.log N:ℂ)^n)*K*compactSingleEuler (U:=U) (D:=D) N (e (.inl 0)) s t-
      (Real.log N:ℂ)^n*K*poleTensor N (fun r=>s (e (.inr r))) (fun r=>t (e (.inr r)))‖≤
      E*(‖K‖*(compactFrequencyWeight k 1 s*compactFrequencyWeight k 1 t)):=by
  let F:=frozenPrimeProduct U D
  let v:ℂ:=Real.log N
  let Q:=poleTensor N (fun r=>s (e (.inr r))) (fun r=>t (e (.inr r)))
  let L:=compactSingleEuler (U:=U) (D:=D) N (e (.inl 0)) s t
  have hF:F^n≠0:=pow_ne_zero _ (frozenPrimeProduct_ne_zero U D)
  have hQ:Q≠0:=poleTensor_ne_zero hN _ _
  change ‖L/(Q/F^n)-1‖≤E at he
  have hid:(F^n*v^n)*K*L-v^n*K*Q=(v^n*Q*K)*(L/(Q/F^n)-1):=by field_simp
  change ‖(F^n*v^n)*K*L-v^n*K*Q‖≤_
  rw [hid,norm_mul,norm_mul]
  have hq:=norm_scaled_pole_tensor hN (fun r=>s (e (.inr r))) (fun r=>t (e (.inr r)))
  have hqw:‖v^n*Q‖≤compactFrequencyWeight k 1 s*compactFrequencyWeight k 1 t:=hq.trans (compact_single_weight_le e s t)
  calc
    _≤((compactFrequencyWeight k 1 s*compactFrequencyWeight k 1 t)*‖K‖)*E:=
      mul_le_mul (mul_le_mul_of_nonneg_right hqw (norm_nonneg K)) he (norm_nonneg _) (by unfold compactFrequencyWeight;positivity)
    _=_:=by ring
#print axioms compact_single_normalized_difference
end
end Erdos287.CompactPole
