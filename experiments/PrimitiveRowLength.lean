import PrimitiveSignedRow
import Mathlib.Tactic
/-! A primitive signed zero-sum row has injective sums along its
proper prefixes, regardless of order. This is the elementary
Davenport length barrier over a finite group. -/
open scoped BigOperators
theorem primitive_prefix_injective {G : Type*} [AddCommGroup G]
    (L : List G)
    (h : ∀ i j : ℕ, i<j → j<L.length → (L.drop i |>.take (j-i)).sum≠0) :
    Function.Injective (fun k : Fin L.length=>(L.take k.val).sum) := by
  intro a b he
  apply Fin.ext
  by_contra hn
  have hs : a.val<b.val ∨ b.val<a.val := by omega
  have hblock (i j : ℕ) (hij : i<j) (hj : j<L.length)
      (heq : (L.take i).sum=(L.take j).sum) : False := by
    have hsplit : L.take j = L.take i ++ (L.drop i).take (j-i) := by
      rw [←List.take_append_drop i L, List.take_append]
      simp [Nat.min_eq_right (Nat.le_of_lt hij),List.length_take,Nat.min_eq_left (by omega : i≤L.length),Nat.le_of_lt hij]
    have he' := congrArg List.sum hsplit
    rw [List.sum_append,←heq] at he'
    exact h i j hij hj (by
      exact add_left_cancel (show (L.take i).sum+(L.drop i |>.take (j-i)).sum=(L.take i).sum+0 by simpa using he'.symm))
  rcases hs with hab|hba
  · exact hblock a b hab b.isLt he
  · exact hblock b a hba a.isLt he.symm
theorem primitive_length_le_card {G : Type*} [AddCommGroup G] [Fintype G]
    (L : List G)
    (h : ∀ i j : ℕ, i<j → j<L.length → (L.drop i |>.take (j-i)).sum≠0) :
    L.length≤Fintype.card G := by
  have hc := Fintype.card_le_of_injective _ (primitive_prefix_injective L h)
  simpa using hc
#print axioms primitive_length_le_card
