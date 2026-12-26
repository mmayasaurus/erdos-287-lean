import HighPrimeExceptionGrowth
import ExceptionalPairLoss
open scoped BigOperators
namespace Erdos287

/-- A finite target for the all-scale approach: independent of how
    the numerator entropy estimate is obtained, enough adjacent high
    prime-factor contacts force a pair with no exceptional label.
    The arithmetic assumptions identify all possible retained rows. -/
theorem high_exception_contact_conflict
    (P N C : Finset ℕ) (L B K : ℕ) (f g : ℕ→ℕ) (sel : ℕ→Bool)
    (hP : ∀ p∈P, p.Prime ∧ L≤p)
    (hN : ∀ n∈N, 0<n → n<L^(B+1))
    (hf : ∀ p∈possibleBadPrimes P N,(C.filter (fun i=>f i=p)).card≤K)
    (hg : ∀ p∈possibleBadPrimes P N,(C.filter (fun i=>g i=p)).card≤K)
    (hc : 2*((N.filter (fun n=>0<n)).card*B*K)<C.card)
    (hl : ∀ i∈C, sel i=true → f i∈possibleBadPrimes P N)
    (hr : ∀ i∈C, sel (i+1)=true → g i∈possibleBadPrimes P N)
    (hgap : ∀ i∈C, sel i=true ∨ sel (i+1)=true) : False := by
  have he := distinct_numerator_exception_budget P N L B hP hN
  have hb : 2*((possibleBadPrimes P N).card*K)<C.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K he)) hc
  obtain ⟨i,hi,h1,h2⟩ := two_bad_label_survivor C (possibleBadPrimes P N) f g K hf hg hb
  rcases hgap i hi with h|h
  · exact h1 (hl i hi h)
  · exact h2 (hr i hi h)

#print axioms high_exception_contact_conflict
end Erdos287
