import CompactBoundedCarry
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A common prime-free multiplier cannot change the first failed
digit. No valuation calculation on the multiplier is necessary. -/
theorem carry_unit_invariant (p L C:ℕ) (U:List ℕ) (hp:p.Prime) (hL:¬p∣L):
    firstCarryFailure p (L*C) (U.map (L*·))=firstCarryFailure p C U := by
  induction U generalizing C with
  | nil => rfl
  | cons u U ih =>
    have hdiv:p∣L*(C+u) ↔ p∣C+u:=by
      constructor
      · intro h
        rcases hp.dvd_mul.mp h with h|h
        · exact False.elim (hL h)
        · exact h
      · exact fun h=>dvd_mul_of_dvd_right h L
    simp only [List.map_cons,firstCarryFailure,←Nat.mul_add]
    by_cases h:p∣C+u
    · rw [if_pos h,if_pos (hdiv.mpr h)]
      have he:L*(C+u)/p=L*((C+u)/p):=by
        obtain ⟨k,hk⟩:=h
        rw [hk]
        simp [Nat.mul_comm p k,←Nat.mul_assoc,hp.ne_zero]
      rw [he,ih]
    · rw [if_neg h,if_neg (fun hh=>h (hdiv.mp hh))]

theorem bounded_unit_invariant (p L C:ℕ) (U:List ℕ) (hp:p.Prime) (hL:¬p∣L):
    boundedFailure p (L*C) (U.map (L*·))=boundedFailure p C U := by
  rw [bounded_failure_same _ _ _ hp.pos,bounded_failure_same _ _ _ hp.pos]
  exact carry_unit_invariant p L C U hp hL
#print axioms carry_unit_invariant
#print axioms bounded_unit_invariant
end Erdos287
