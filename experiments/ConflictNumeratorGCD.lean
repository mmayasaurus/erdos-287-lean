module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace Erdos287
open Finset

/-- A prime hits a list of cleared numerators precisely when it
divides their product, with no need to enumerate witness pairs. -/
theorem prime_divides_product_iff_hit (p : ℕ) (S : Finset ℕ) (hp : p.Prime) :
    p∣(∏ n∈S,n) ↔ ∃ n∈S,p∣n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | @insert a S ha ih =>
    rw [prod_insert ha,hp.dvd_mul,ih]
    simp only [mem_insert]
    constructor
    · rintro (h|⟨n,hn,hd⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨n,Or.inr hn,hd⟩
    · rintro ⟨n,he|hm,hd⟩
      · exact Or.inl (he ▸ hd)
      · exact Or.inr ⟨n,hm,hd⟩

/-- Competing numerator lists produce a prime-row conflict precisely
when the prime divides their product gcd but not the joint product. -/
theorem competing_numerator_gcd (p : ℕ) (A B C : Finset ℕ) (hp : p.Prime) :
    ((∃ n∈A,p∣n) ∧ (∃ n∈B,p∣n) ∧ ¬(∃ n∈C,p∣n)) ↔
      p∣Nat.gcd (∏ n∈A,n) (∏ n∈B,n) ∧ ¬p∣(∏ n∈C,n) := by
  rw [Nat.dvd_gcd_iff,prime_divides_product_iff_hit p A hp,
    prime_divides_product_iff_hit p B hp,prime_divides_product_iff_hit p C hp]
  tauto
#print axioms competing_numerator_gcd
end Erdos287
