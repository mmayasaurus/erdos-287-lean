module
public import Std
@[expose] public section
namespace Erdos287
/-- A consecutive interval of length at most q contains at most one
representative of each residue modulo q.  Thus after exact removal
of extreme-size counts, tracking size classes can recover exact sizes. -/
theorem size_class_unique (q lo hi a b : Nat)
    (hq : 0<q) (hwidth : hi<lo+q)
    (ha : lo≤a ∧ a≤hi) (hb : lo≤b ∧ b≤hi)
    (hmod : a%q=b%q) : a=b := by
  have h1 : a%q+q*(a/q)=a := Nat.mod_add_div a q
  have h2 : b%q+q*(b/q)=b := Nat.mod_add_div b q
  rcases Nat.lt_trichotomy (a/q) (b/q) with h|h|h
  · have hl := Nat.mul_le_mul_left q (show a/q+1≤b/q by omega)
    rw [Nat.mul_add, Nat.mul_one] at hl
    omega
  · rw [h] at h1
    omega
  · have hl := Nat.mul_le_mul_left q (show b/q+1≤a/q by omega)
    rw [Nat.mul_add, Nat.mul_one] at hl
    omega
/-- Rosa's size/depth tradeoff ensures the unknown interior sizes are
distinct modulo q at a depth-d-minus-one parent. -/
theorem size_tradeoff_unique (n q r d a b : Nat)
    (hq : 0<q) (hd : 1≤d) (hbudget : n≤q+2*r+d)
    (ha : r+1≤a ∧ a+r+d≤n)
    (hb : r+1≤b ∧ b+r+d≤n)
    (hmod : a%q=b%q) : a=b := by
  exact size_class_unique q (r+1) (n-r-d) a b hq (by omega)
    ⟨ha.1,by omega⟩ ⟨hb.1,by omega⟩ hmod
#print axioms size_class_unique
#print axioms size_tradeoff_unique
end Erdos287
