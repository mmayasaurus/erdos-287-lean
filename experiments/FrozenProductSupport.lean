import FrozenRowUnion
import Mathlib.RingTheory.Coprime.Lemmas
open scoped BigOperators
/-- The actual support of a product of pairwise coprime prime powers
is contained in the union of their individual supports. Even a huge
product modulus therefore need not affect many denominator choices. -/
theorem frozen_product_support_bound {R : Type*} [DecidableEq R]
    (rows : Finset R) (S : Finset ℕ) (D : ℕ)
    (p e k : R→ℕ) (M : ℕ) (hD : D≠0)
    (hrow : ∀ r∈rows,(p r).Prime ∧ D.factorization (p r)=e r ∧
      0 < k r ∧ k r≤e r ∧ M < p r^(e r+1))
    (hS : ∀ n∈S,0 < n ∧ n≤M ∧ n∣D)
    (hc : (rows : Set R).Pairwise (fun i j=>IsCoprime (p i^k i) (p j^k j))) :
    (S.filter fun n=>¬ (∏ r∈rows,p r^k r)∣D/n).card≤∑ r∈rows,(p r^k r-1) := by
  classical
  apply le_trans (Finset.card_le_card (t:=rows.biUnion (fun r=>S.filter fun n=>¬p r^k r∣D/n)) ?_)
  · exact frozen_union_budget rows S D p e k M hD hrow hS
  · intro n hn
    obtain ⟨hnS,hn⟩ := Finset.mem_filter.mp hn
    by_contra h
    apply hn
    apply Finset.prod_dvd_of_coprime hc
    intro r hr
    by_contra hh
    exact h (Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨hnS,hh⟩⟩)
#print axioms frozen_product_support_bound

/-- For a joint modulus, agreement on its nonzero support gives
exact equality of cleared residues, not merely separate estimates. -/
theorem frozen_product_preserves (S A B : Finset ℕ) (D m : ℕ)
    (hA : A⊆S) (hB : B⊆S)
    (hf : A∩(S.filter fun n=>¬m∣D/n)=B∩(S.filter fun n=>¬m∣D/n)) :
    (∑ n∈A,(D/n:ℕ))%m=(∑ n∈B,(D/n:ℕ))%m := by
  classical
  have he := frozen_support_preserves S A B (S.filter fun n=>¬m∣D/n)
    (fun n : ℕ=>((D/n:ℕ):ZMod m)) hA hB (by
      intro n hn hh
      exact Finset.mem_filter.mpr ⟨hn,fun hd=>hh ((ZMod.natCast_eq_zero_iff _ _).mpr hd)⟩) hf
  rw [←Nat.cast_sum,←Nat.cast_sum] at he
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp he
#print axioms frozen_product_preserves
