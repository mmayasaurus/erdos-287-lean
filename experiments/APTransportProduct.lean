module
public import APTransport
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.Coprime.Lemmas
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators
/-- Collect potentially many distinct transported primes into a single
divisibility obligation on the exterior of a block. -/
theorem triple_transport_product (a b c L : ℕ) (ys : List ℕ) (P : Finset ℕ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hP : ∀ p∈P, p.Prime ∧ p∣a ∧ ¬p∣b ∧ ¬p∣c)
    (hL : 0<L) (hy : ∀ d∈ys, 0<d ∧ d∣L)
    (he : unitSum ([a,b,c]++ys)=1) : (∏ p∈P,p)∣L := by
  have hprod : (∏ p∈P,(p : ℤ))∣(L : ℤ) := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hne
      apply Nat.isCoprime_iff_coprime.mpr
      exact (hP p hp).1.coprime_iff_not_dvd.mpr
        (fun hd => hne (((hP q hq).1.dvd_iff_eq (hP p hp).1.ne_one).mp hd).symm)
    · intro p hp
      obtain ⟨hprime,hpa,hpb,hpc⟩ := hP p hp
      exact_mod_cast triple_prime_transported a b c p L ys hprime ha hb hc hpa hpb hpc hL hy he
  have hcst : ((∏ p∈P,p : ℕ) : ℤ) = ∏ p∈P,(p : ℤ) := by push_cast; rfl
  rw [← hcst] at hprod
  exact_mod_cast hprod

#print axioms triple_transport_product
end Erdos287
