module
public import RowNeighborhood
public import GapRangeSecant
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open scoped BigOperators

theorem neighbor_mass_strict (d : Nat) (hd : 1<d) :
    2/(d:Rat) < 1/((d-1:Nat):Rat)+1/((d+1:Nat):Rat) := by
  have hcast : ((d-1:Nat):Rat)=(d:Rat)-1 := by rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
  rw [hcast,Nat.cast_add,Nat.cast_one]
  have hdq : (1:Rat)<(d:Rat) := by exact_mod_cast hd
  have hm : 0<(d:Rat)-1 := sub_pos.mpr hdq
  have hp : 0<(d:Rat)+1 := by linarith
  have hD : 0<(d:Rat)*((d:Rat)-1)*((d:Rat)+1) := mul_pos (mul_pos (by linarith) hm) hp
  rw [div_add_div _ _ (ne_of_gt hm) (ne_of_gt hp)]
  apply (div_lt_div_iff₀ (by linarith : 0<(d:Rat)) (mul_pos hm hp)).2
  nlinarith

#print axioms neighbor_mass_strict
end Erdos287
