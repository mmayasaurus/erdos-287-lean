import CompactPrimeGridDisjunction
import Mathlib.RingTheory.Coprime.Lemmas
open scoped BigOperators
namespace Erdos287.CompactPole

/-- Chen's numerator prime-budget method applied dually to actual
required denominator factors: disjoint pairs force independent costs. -/
theorem disjoint_prime_disjunction_product {I:Type*} [DecidableEq I]
    (E:Finset I) (p q:I→ℕ) (D:ℕ)
    (hprime:∀ i∈E,(p i).Prime ∧ (q i).Prime)
    (hsep:∀ i∈E,∀ j∈E,i≠j→p i≠p j ∧ p i≠q j ∧ q i≠p j ∧ q i≠q j)
    (hreq:∀ i∈E,p i∣D ∨ q i∣D) :
    ∃ r:I→ℕ, (∀ i∈E,r i=p i ∨ r i=q i) ∧ (∏ i∈E,r i)∣D := by
  classical
  let r:=fun i=>if p i∣D then p i else q i
  have hr:∀ i∈E,r i=p i ∨ r i=q i:=by
    intro i hi
    dsimp [r]
    split_ifs <;> simp
  have hd:∀ i∈E,r i∣D:=by
    intro i hi
    dsimp [r]
    split_ifs with h
    · exact h
    · exact (hreq i hi).resolve_left h
  have hpr:∀ i∈E,(r i).Prime:=by
    intro i hi
    rcases hr i hi with h|h
    · rw [h]; exact (hprime i hi).1
    · rw [h]; exact (hprime i hi).2
  have hc:(↑E:Set I).Pairwise (fun i j=>IsCoprime (r i:ℤ) (r j:ℤ)):=by
    intro i hi j hj hij
    apply Nat.Coprime.isCoprime
    apply (Nat.coprime_primes (hpr i hi) (hpr j hj)).2
    obtain ⟨h1,h2,h3,h4⟩:=hsep i hi j hj hij
    rcases hr i hi with hi'|hi' <;> rcases hr j hj with hj'|hj' <;>
      rw [hi',hj'] <;> assumption
  have hh:(∏ i∈E,(r i:ℤ))∣(D:ℤ):=
     Finset.prod_dvd_of_coprime hc (fun i hi=>by exact_mod_cast hd i hi)
  rw [←Nat.cast_prod] at hh
  exact ⟨r,hr,by exact_mod_cast hh⟩

theorem disjoint_prime_disjunction_den_bound {I:Type*} [DecidableEq I]
    (E:Finset I) (p q:I→ℕ) (D:ℕ) (hD:0<D)
    (hprime:∀ i∈E,(p i).Prime ∧ (q i).Prime)
    (hsep:∀ i∈E,∀ j∈E,i≠j→p i≠p j ∧ p i≠q j ∧ q i≠p j ∧ q i≠q j)
    (hreq:∀ i∈E,p i∣D ∨ q i∣D) :
    (∏ i∈E,min (p i) (q i))≤D := by
  obtain ⟨r,hr,hd⟩:=disjoint_prime_disjunction_product E p q D hprime hsep hreq
  apply le_trans _ (Nat.le_of_dvd hD hd)
  apply Finset.prod_le_prod
  intro i hi
  rcases hr i hi with h|h
  · rw [h];exact min_le_left _ _
  · rw [h];exact min_le_right _ _
#print axioms disjoint_prime_disjunction_product
#print axioms disjoint_prime_disjunction_den_bound
end Erdos287.CompactPole
