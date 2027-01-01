/- CORRECTION (2027-01-01): the rendered Peng PDF Lemma 4.1 uses b_s + 4δ², not b_s + 4δ. The calculations below involving the linear-cost expression are hypothetical and establish no discrepancy in the paper. See CompactPengCorrectedLevel.lean. -/
import CompactSieveSupportLCM
import CompactPengExactBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- Quantify exactly how much uniform overlap would be required
to remove the printed gap in the 26-group level budget. A common
factor of size at least N^(23/20000) cancels the excess. -/
theorem peng26_overlap_level (N:ℝ) (hN:1≤N) (D E:ℕ)
    (hDE:((D*E:ℕ):ℝ)≤N^(10823/20000:ℝ))
    (hcredit:N^(23/20000:ℝ)≤(Nat.gcd D E:ℝ)) :
    (Nat.lcm D E:ℝ)≤N^(27/50:ℝ) := by
  have hn:0<N:=by linarith
  have hp:0<N^(23/20000:ℝ):=Real.rpow_pos_of_pos hn _
  have hc:0≤(Nat.lcm D E:ℝ):=by positivity
  have hl:((Nat.lcm D E:ℕ):ℝ)*(Nat.gcd D E:ℝ)=((D*E:ℕ):ℝ):=by exact_mod_cast support_lcm_exact_credit D E
  have h1:((Nat.lcm D E:ℕ):ℝ)*N^(23/20000:ℝ)≤N^(10823/20000:ℝ) :=
    (mul_le_mul_of_nonneg_left hcredit hc).trans (hl.le.trans hDE)
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [←Real.rpow_add hn,show (23/20000:ℝ)+27/50=10823/20000 by norm_num]
  simpa [mul_comm] using h1

/-- If the supports are coprime they receive no such positive
power credit, at any scale above one. -/
theorem peng26_coprime_credit_impossible (N:ℝ) (hN:1<N) (D E:ℕ)
    (hc:Nat.Coprime D E) :
    ¬N^(23/20000:ℝ)≤(Nat.gcd D E:ℝ) := by
  rw [hc.gcd_eq_one,Nat.cast_one]
  exact not_le_of_gt (Real.one_lt_rpow hN (by norm_num))

#print axioms peng26_overlap_level
#print axioms peng26_coprime_credit_impossible
end Erdos287.CompactPole

namespace Erdos287.CompactPole
/-- Uniform overlap credit cannot be inferred from upper bounds
on the two supports alone: squarefree coprime supports reach
the full product exactly. -/
theorem peng26_overlap_upper_bounds_insufficient :
    ∃ D E:ℕ, Nat.Coprime D E ∧ Squarefree D ∧ Squarefree E ∧
      100<D ∧ 100<E ∧ Nat.lcm D E=D*E := by
  refine ⟨101,103,by decide,?_,?_,by decide,by decide,?_⟩
  · exact (by decide:Nat.Prime 101).squarefree
  · exact (by decide:Nat.Prime 103).squarefree
  · exact coprime_support_no_credit 101 103 (by decide)

#print axioms peng26_overlap_upper_bounds_insufficient
end Erdos287.CompactPole
