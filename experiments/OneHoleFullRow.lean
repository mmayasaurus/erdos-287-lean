module
public import OneHoleActual
public import RowRequestBridge
public import Mathlib.Data.Nat.Prime.Basic
@[expose] public section
namespace Erdos287
/-- Exactly one missing free residue still forbids simultaneous
inclusion in a genuine reciprocal-sum row. -/
theorem one_hole_actual_conflict (xs : List Nat) (hpos : ∀ d∈xs,0<d)
    (he : numer xs=denom xs) (ho : xs.Pairwise (· < ·))
    (hb : ∀ d∈xs,1397≤d ∧ d≤2794)
    (ha : 1524∈xs) (hc : 2794∈xs) : False := by
  apply forbidden_row_request 127 232792560 xs (List.range' 11 12) [12,22]
    (by decide) _ hpos he (by decide) _ (by decide +kernel) _ one_hole_joint_missing
  · intro r hr h1 h2
    have hp : Nat.Prime 127 := by decide
    have h := (Nat.dvd_prime hp).mp hr
    omega
  · apply bounded_row_sublist 127 1397 2794 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2
    apply List.mem_range'.mpr
    exact ⟨k-11,by omega,by omega⟩
  · intro c hc'
    simp at hc'
    rcases hc' with rfl|rfl
    · exact ha
    · exact hc
#print axioms one_hole_actual_conflict
end Erdos287
