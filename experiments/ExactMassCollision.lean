module
public import Window
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287

/-- Equal count, denominator sum and reciprocal sum do not identify an
omission triple, even under arbitrary positive rescaling. -/
theorem scaled_omission_collision (m : ℕ) (hm : 0 < m) :
    [9*m,15*m,18*m] ≠ [10*m,12*m,20*m] ∧
    ( [9*m,15*m,18*m] : List ℕ).sum = ([10*m,12*m,20*m] : List ℕ).sum ∧
    unitSum [9*m,15*m,18*m] = unitSum [10*m,12*m,20*m] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hh : 9*m = 10*m := by simpa using congrArg List.head? h
    omega
  · simp
    omega
  · simp [unitSum, Nat.cast_mul]
    have h : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    field_simp
    <;> ring

/-- The two corresponding gap-valid paths are distinct but have
identical reciprocal mass, size and total denominator sum. -/
theorem exact_path_collision :
    let xs : List ℕ := [8,10,11,12,13,14,16,17,19,20,21]
    let ys : List ℕ := [8,9,11,13,14,15,16,17,18,19,21]
    xs ≠ ys ∧ xs.length = ys.length ∧ xs.sum = ys.sum ∧
      smallGaps xs ∧ smallGaps ys ∧ unitSum xs = unitSum ys := by
  simp only [smallGaps]
  decide +kernel
#print axioms scaled_omission_collision
#print axioms exact_path_collision
end Erdos287
