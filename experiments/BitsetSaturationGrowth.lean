module
public import SaturationCertificate
@[expose] public section
namespace Erdos287
/-- If a set bit is present at a residue, adding optional weights cannot
remove it. -/
theorem bitReach_append_keeps (p : Nat) (a b : List Nat) (r : Nat)
    (h : (bitReach p b).testBit r = true) :
    (bitReach p (a++b)).testBit r = true := by
  induction a with
  | nil => exact h
  | cons w ws ih =>
    simp only [List.cons_append,bitReach,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inl ih
/-- Saturation propagates to any prefixed optional weights, uniformly. -/
theorem saturated_append_support (p : Nat) (hp : 0 < p) (a b : List Nat)
    (h : bitReach p b = 2^p-1) (r : Nat) (hr : r < p) :
    ∃ vs : List Nat, vs.Sublist (a++b) ∧ vs.sum % p = r := by
  apply bitReach_sound p hp _ r hr
  apply bitReach_append_keeps
  rw [h,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hr
#print axioms saturated_append_support
end Erdos287
