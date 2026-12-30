import ValuationCarry
import CompactPartialPowerPole
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Exact index of the first obstructed digit, rather than a Boolean
answer about complete cancellation. -/
def firstCarryFailure (p C:ℕ) : List ℕ→Option ℕ
  | []=>none
  | u::U=>if p∣C+u then (firstCarryFailure p ((C+u)/p) U).map Nat.succ else some 0

theorem first_carry_failure_exact (p C:ℕ) (U:List ℕ) (f:ℕ) (hp:p.Prime)
    (h:firstCarryFailure p C U=some f):
    f<U.length ∧ p^f∣C+layerValue p U ∧ ¬p^(f+1)∣C+layerValue p U := by
  induction U generalizing C f with
  | nil => simp [firstCarryFailure] at h
  | cons u U ih =>
    by_cases hd:p∣C+u
    · rw [firstCarryFailure,if_pos hd] at h
      cases hnext:firstCarryFailure p ((C+u)/p) U with
      | none => simp [hnext] at h
      | some k =>
        simp [hnext] at h
        subst f
        obtain ⟨hf,hv,hn⟩:=ih ((C+u)/p) k hnext
        have hEq:C+layerValue p (u::U)=p*((C+u)/p+layerValue p U):=by
          simp only [layerValue,Nat.mul_add,Nat.mul_div_cancel' hd]
          omega
        refine ⟨by simp;omega,?_,?_⟩
        · rw [hEq,pow_succ']
          exact Nat.mul_dvd_mul_left p hv
        · rw [hEq,pow_succ']
          intro hh
          exact hn (Nat.dvd_of_mul_dvd_mul_left hp.pos hh)
    · rw [firstCarryFailure,if_neg hd] at h
      simp at h
      subst f
      refine ⟨by simp,by simp,?_⟩
      simp only [zero_add,pow_one,layerValue,Nat.add_assoc] 
      intro hh
      apply hd
      exact (Nat.dvd_add_iff_left (dvd_mul_right p (layerValue p U))).mpr (by simpa [Nat.add_assoc] using hh)

theorem first_carry_success_exact (p C:ℕ) (U:List ℕ) (hp:p.Prime)
    (h:firstCarryFailure p C U=none):
    p^U.length∣C+layerValue p U := by
  induction U generalizing C with
  | nil=>simp
  | cons u U ih =>
    by_cases hd:p∣C+u
    · rw [firstCarryFailure,if_pos hd] at h
      have hn:firstCarryFailure p ((C+u)/p) U=none:=by
        cases hh:firstCarryFailure p ((C+u)/p) U <;> simp_all
      have hEq:C+layerValue p (u::U)=p*((C+u)/p+layerValue p U):=by
        simp only [layerValue,Nat.mul_add,Nat.mul_div_cancel' hd]
        omega
      rw [hEq,List.length_cons,pow_succ']
      exact Nat.mul_dvd_mul_left p (ih _ hn)
    · simp [firstCarryFailure,hd] at h

#print axioms first_carry_failure_exact
#print axioms first_carry_success_exact
end Erdos287
