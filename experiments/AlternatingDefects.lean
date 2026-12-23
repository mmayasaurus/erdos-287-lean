module
public import Std
@[expose] public section
namespace Erdos287

/-- The parity invariant of a strictly alternating selection. -/
theorem alternating_parity (x : Nat → Nat) (m n : Nat)
    (hord : m ≤ n)
    (hedge : ∀ i, m ≤ i → i < n → x i + x (i+1)=1) :
    ((n-m)%2=0 → x n=x m) ∧ ((n-m)%2=1 → x n+x m=1) := by
  induction n with
  | zero =>
    have hm : m=0 := by omega
    subst m
    simp
  | succ n ih =>
    by_cases he : m=n+1
    · subst m
      simp
    · have hm : m≤n := by omega
      have hprev := ih hm (fun i hmi hin => hedge i hmi (by omega))
      have hl := hedge n hm (by omega)
      constructor
      · intro hp
        have hp' : (n-m)%2=1 := by omega
        have hh := hprev.2 hp'
        omega
      · intro hp
        have hp' : (n-m)%2=0 := by omega
        have hh := hprev.1 hp'
        omega

/-- Opposite-parity omitted sites force a retained-retained adjacent pair. -/
theorem opposite_zeros_force_defect (x : Nat → Nat) (m n : Nat)
    (hord : m≤n) (hpar : (n-m)%2=1)
    (hzero1 : x m=0) (hzero2 : x n=0)
    (hgap : ∀ i, m≤i → i<n → 1≤x i+x (i+1)) :
    ∃ i, m≤i ∧ i<n ∧ 2≤x i+x (i+1) := by
  classical
  apply Classical.byContradiction
  intro hn
  have he : ∀ i, m≤i → i<n → x i+x (i+1)=1 := by
    intro i hmi hin
    have hl := hgap i hmi hin
    have hh : ¬ 2≤x i+x (i+1) := fun h => hn ⟨i,hmi,hin,h⟩
    omega
  have h := (alternating_parity x m n hord he).2 hpar
  omega

#print axioms alternating_parity
#print axioms opposite_zeros_force_defect
end Erdos287
