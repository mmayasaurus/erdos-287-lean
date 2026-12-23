module
public import Std
@[expose] public section
namespace Erdos287
/-- If the lower digits cannot carry, the quotient of a sum is the sum
of quotients. This is the core no-carry step for packed subset counts. -/
theorem packed_add_quot (a b q : Nat) (hq : 0<q)
    (h : a%q+b%q<q) : (a+b)/q=a/q+b/q := by
  have ha := Nat.mod_add_div a q
  have hb := Nat.mod_add_div b q
  have hc : a+b=q*(a/q+b/q)+(a%q+b%q) := by
    rw [Nat.mul_add]
    omega
  rw [hc, Nat.mul_add_div hq]
  rw [Nat.div_eq_of_lt h,Nat.add_zero]
/-- A packed digit of two vectors adds exactly when both the lower
part and the chosen digit have no carry. -/
theorem packed_add_digit (a b base q : Nat) (hq : 0<q)
    (hl : a%q+b%q<q)
    (hd : (a/q)%base+(b/q)%base<base) :
    ((a+b)/q)%base=(a/q)%base+(b/q)%base := by
  rw [packed_add_quot a b q hq hl, Nat.add_mod, Nat.mod_eq_of_lt hd]
#print axioms packed_add_quot
#print axioms packed_add_digit
end Erdos287
