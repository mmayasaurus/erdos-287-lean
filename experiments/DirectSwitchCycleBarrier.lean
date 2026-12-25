import Mathlib.Tactic
open scoped BigOperators
/-- For a direct high-prime two-switch relation, equal coefficients
from distinct cofactors require opposite signs and complementary
cofactors. Here a,b model inverse residues, not the cofactors themselves. -/
theorem direct_signed_coefficients (p a b : ℕ) (ha : a<p) (hb : b<p)
    (hne : a≠b) (s t : Bool)
    (h : (if s then a else p-a)%p=(if t then b else p-b)%p)
    (ha0 : 0<a) (hb0 : 0<b) :
    s≠t ∧ a+b=p := by
  have hpa : p-a<p := by omega
  have hpb : p-b<p := by omega
  cases s <;> cases t <;> simp [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hpa,Nat.mod_eq_of_lt hpb] at h ⊢ <;> omega
#print axioms direct_signed_coefficients
/-- Contact signs at opposite endpoints of each switch, combined with
the per-row sign rule, force the parity of XOR labels to equal the
number of vertices. In particular, even cycles are consistent. -/
theorem direct_even_cycle_consistent {n : ℕ} (left right label : Fin n→Bool)
    (f : Equiv.Perm (Fin n))
    (hcontact : ∀ i,right i = !left (f i))
    (hrow : ∀ i,label i=Bool.xor (left i) (right i))
    (hn : n%2=0) :
    (∑ i, if label i then (1:ℕ) else 0)%2=0 := by
  let x : Fin n→ℕ := fun i=>if left i then 1 else 0
  have hh (i : Fin n) :
      (if label i then (1:ℕ) else 0) + x i+x (f i) =
        1+2*(if left i && left (f i) then 1 else 0) := by
    rw [hrow i,hcontact i]
    unfold x
    cases left i <;> cases left (f i) <;> decide
  have hs : (∑ i : Fin n,((if label i then (1:ℕ) else 0)+x i+x (f i))) =
       ∑ i : Fin n,(1+2*(if left i && left (f i) then 1 else 0)) :=
    Finset.sum_congr rfl (fun i _=>hh i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp f x,
    Finset.sum_add_distrib,←Finset.mul_sum] at hs
  have hc : (∑ _i : Fin n, (1:ℕ))=n := by simp
  rw [hc] at hs
  omega
#print axioms direct_even_cycle_consistent
