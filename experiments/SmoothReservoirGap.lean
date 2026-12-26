import Mathlib.Tactic
import HighCongruenceReduction
open scoped BigOperators
namespace Erdos287
/-- Any two consecutive forbidden sites inside the span of a
    gap-safe mask contradict the gap rule. This directly captures
    the deterministic obstruction to a smooth-only reservoir. -/
theorem gap_safe_forbidden_pair (S:Finset ℕ) (a b n:ℕ)
    (hg:gapSafe S a b) (ha:a≤n) (hb:n<b)
    (h1:n∉S) (h2:n+1∉S) : False := by
  have h := hg.2.2 n ha hb
  exact h.elim h1 h2
#print axioms gap_safe_forbidden_pair
end Erdos287
