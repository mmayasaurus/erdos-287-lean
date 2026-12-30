import CompactCarryResidualDepth
open scoped BigOperators
namespace Erdos287
open CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The returned depth is zero exactly when all tested digits clear. -/
def carryResidualDepth (p C:ℕ) (U:List ℕ):ℕ :=
  match firstCarryFailure p C U with
  | none=>0
  | some f=>U.length-f

theorem carry_residual_depth_exact (p C L:ℕ) (U:List ℕ) (hp:p.Prime)
    (hL:0<L) (hLp:¬p∣L):
    (((C+layerValue p U:ℕ):ℚ)/(p^U.length*L:ℕ)).den.factorization p=
      carryResidualDepth p C U := by
  cases h:firstCarryFailure p C U with
  | none =>
    have hclear:=first_carry_success_clears p C L U hp hL hLp h
    have hn:(((C+layerValue p U:ℕ):ℚ)/(p^U.length*L:ℕ)).den.factorization p=0:=by
      by_contra! hh
      apply hclear
      have hq:p^1∣(((C+layerValue p U:ℕ):ℚ)/(p^U.length*L:ℕ)).den:=
        (hp.pow_dvd_iff_le_factorization (by exact Rat.den_ne_zero _)).mpr (by omega)
      simpa using hq
    simpa [carryResidualDepth,h] using hn
  | some f =>
    simpa [carryResidualDepth,h] using first_carry_failure_residual p C L U f hp hL hLp h

/-- A partially cleared dyadic chain can fail late; all early
cancellation digits are correctly reflected in the reported depth. -/
theorem carry_failure_examples :
    firstCarryFailure 2 0 [2,3,1,2]=some 2 ∧
    carryResidualDepth 2 0 [2,3,1,2]=2 ∧
    carryResidualDepth 3 0 [3,2,0]=1 ∧
    carryResidualDepth 3 0 [3,2,2]=0 := by decide +kernel
#print axioms carry_residual_depth_exact
#print axioms carry_failure_examples
end Erdos287
