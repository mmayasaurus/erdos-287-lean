module
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Erdos287
/-- If the old terminal pair is within two sites, replacing it with two
strictly smaller distinct denominators strictly increases reciprocal mass. -/
theorem terminal_pair_no_equal_mass (a b c d : Nat)
    (ha : 0 < a) (hab : a < b) (hgap : b ≤ a+2)
    (hc : 0 < c) (hcd : c < d) (hdb : d < b) :
    (1 : ℚ)/(a : ℚ) + 1/(b : ℚ) < 1/(c : ℚ) + 1/(d : ℚ) := by
  have hca : c ≤ a := by omega
  have ha' : (0:ℚ) < a := by exact_mod_cast ha
  have hb' : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have hc' : (0:ℚ) < c := by exact_mod_cast hc
  have hd' : (0:ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  have h1 : (1:ℚ)/(a:ℚ) ≤ 1/(c:ℚ) := one_div_le_one_div_of_le hc' (by exact_mod_cast hca)
  have h2 : (1:ℚ)/(b:ℚ) < 1/(d:ℚ) := one_div_lt_one_div_of_lt hd' (by exact_mod_cast hdb)
  linarith
#print axioms terminal_pair_no_equal_mass
end Erdos287
