-- Adaptation of the pointwise normalized Euler-to-pole comparison in Peng's
-- SmallJointMainTerm, commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
import CompactPengSmallJointLow
import CompactPengActualCappedTail
namespace Erdos287.CompactPole
noncomputable section
open Erdos287.BFMCoefficients Erdos287.ZeroMomentMellin Erdos287.EulerFactors Erdos287.SinglePrimeMoment
set_option maxHeartbeats 2000000
theorem compact_joint_normalized_difference {k n U D y : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) {N : ℝ} (hN : 1 < N)
    (s t : Fin k → ℝ) (K : ℂ) {E : ℝ} (hE : 0 ≤ E)
    (he : ‖(∏' p : OutsidePrime (preSieveModulus U D),
        markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p s t) /
      ((preSievedPrimeProduct y (preSieveModulus U D) : ℂ) *
        frozenPoleModel U D N (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r)))) - 1‖ ≤ E) :
    ‖((preSievedPrimeProduct y (preSieveModulus U D) : ℂ)⁻¹ *
        frozenPrimeProduct U D ^ n * ((Real.log N : ℂ)^n)) * K *
      (∏' p : OutsidePrime (preSieveModulus U D),
        markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p s t) -
      (Real.log N : ℂ)^n * K * poleTensor N
        (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r)))‖ ≤
      E * (‖K‖ * ∏ r, (1 + |s (e (.inr r))|) * (1 + |t (e (.inr r))|)) := by
  let P := (preSievedPrimeProduct y (preSieveModulus U D) : ℂ)
  let F := frozenPrimeProduct U D
  let v := (Real.log N : ℂ)
  let Q := poleTensor N (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r)))
  let L := ∏' p : OutsidePrime (preSieveModulus U D),
        markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p s t
  have hP : P ≠ 0 := Complex.ofReal_ne_zero.mpr (preSievedPrimeProduct_pos y _).ne'
  have hF : F^n ≠ 0 := pow_ne_zero _ (frozenPrimeProduct_ne_zero U D)
  have hQ : Q ≠ 0 := poleTensor_ne_zero hN _ _
  change ‖L / (P * (Q / F^n)) - 1‖ ≤ E at he
  have hid : (P⁻¹*F^n*v^n)*K*L - v^n*K*Q =
      (v^n*Q*K)*(L/(P*(Q/F^n))-1) := by
    field_simp
  change ‖(P⁻¹*F^n*v^n)*K*L-v^n*K*Q‖ ≤ _
  rw [hid, norm_mul, norm_mul]
  have hq := norm_scaled_pole_tensor hN (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r)))
  change ‖v^n*Q‖ ≤ _ at hq
  calc
    _ ≤ ((∏ r, (1 + |s (e (.inr r))|) * (1 + |t (e (.inr r))|))*‖K‖)*E :=
      mul_le_mul (mul_le_mul_of_nonneg_right hq (norm_nonneg K)) he (norm_nonneg _) (by positivity)
    _ = _ := by ring
#print axioms compact_joint_normalized_difference
end
end Erdos287.CompactPole
