module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace Erdos287
/-- Two disjoint two-hole patterns with equal count and first moment
differ by a reciprocal amount of order n^-3 (for fixed spacing s). -/
theorem two_hole_difference (n s : ℚ) (hn : 0<n) (hs : 0<s) :
    1/n+1/(n+3*s)-(1/(n+s)+1/(n+2*s)) =
    (2*s^2*(2*n+3*s))/(n*(n+s)*(n+2*s)*(n+3*s)) := by
  field_simp
  ring

theorem two_hole_difference_pos (n s : ℚ) (hn : 0<n) (hs : 0<s) :
    0<1/n+1/(n+3*s)-(1/(n+s)+1/(n+2*s)) := by
  rw [two_hole_difference n s hn hs]
  positivity

/-- A single-hole slide changes reciprocal mass by O(n^-2). -/
theorem one_hole_step (n : ℚ) (hn : 0<n) :
    1/n-1/(n+1)=1/(n*(n+1)) := by
  field_simp
  ring

/-- Four holes on each side, matching the first two moments.
The exact positive reciprocal difference is of order n^-4. -/
theorem four_hole_difference (n s : ℚ) (hn : 0<n) (hs : 0<s) :
    1/n-1/(n+s)-1/(n+2*s)+1/(n+3*s)-1/(n+4*s)+1/(n+5*s)+1/(n+6*s)-1/(n+7*s) =
    (48*s^3*(n^4+14*n^3*s+70*n^2*s^2+147*n*s^3+105*s^4))/
      (n*(n+s)*(n+2*s)*(n+3*s)*(n+4*s)*(n+5*s)*(n+6*s)*(n+7*s)) := by
  field_simp
  ring

theorem four_hole_difference_pos (n s : ℚ) (hn : 0<n) (hs : 0<s) :
    0<1/n-1/(n+s)-1/(n+2*s)+1/(n+3*s)-1/(n+4*s)+1/(n+5*s)+1/(n+6*s)-1/(n+7*s) := by
  rw [four_hole_difference n s hn hs]
  positivity

#print axioms four_hole_difference
#print axioms four_hole_difference_pos
#print axioms two_hole_difference
#print axioms two_hole_difference_pos
#print axioms one_hole_step
end Erdos287
