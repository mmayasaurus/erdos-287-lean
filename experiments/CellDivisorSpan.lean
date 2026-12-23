module
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
@[expose] public section
namespace Erdos287

/-- If a common divisor exceeds the entire span, no two different
denominators in the cell can contain that divisor. -/
theorem common_divisor_le_span (a b q D : ℕ)
    (hab : a<b) (hspan : b-a≤D) (ha : q∣a) (hb : q∣b) :
    q≤D := by
  have hd : q∣b-a := Nat.dvd_sub hb ha
  exact (Nat.le_of_dvd (by omega) hd).trans hspan

theorem large_divisor_unique_in_cell (a b q D : ℕ)
    (hspan : a≤b ∧ b-a≤D) (hq : D<q) (ha : q∣a) (hb : q∣b) : a=b := by
  by_contra hne
  have hab : a<b := by omega
  exact (not_lt_of_ge (common_divisor_le_span a b q D hab hspan.2 ha hb)) hq

#print axioms common_divisor_le_span
#print axioms large_divisor_unique_in_cell
end Erdos287
