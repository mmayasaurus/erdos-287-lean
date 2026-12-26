import ActualHighPrimeExceptions
import ReciprocalEntropySmooth
import ExceptionalPairLoss
open scoped BigOperators
namespace Erdos287

/-- All-scale deterministic reduction: enough neighboring large-prime
    contacts rule out any original gap-two sum-one list containing the
    contact interval. The count budget uses distinct reciprocal sums.
    No prime distribution is assumed except for the explicit contact count. -/
theorem entropy_contacts_exclude_list
    (xs : List ℕ) (M K A D₀ B L E : ℕ) (P V Q C : Finset ℕ)
    (f g : ℕ→ℕ)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d)
    (hhi : ∀ d∈xs,d≤M) (he : numer xs=denom xs)
    (hA : 0<A) (hD₀ : 0<D₀)
    (hd : ∀ n∈Finset.Icc 1 K,0<n ∧ n∣A)
    (hd₀ : ∀ n∈Finset.Icc 1 K∩V,0<n ∧ n∣D₀)
    (hB : ∑ n∈Finset.Icc 1 K∩V,D₀/n≤B)
    (hP : ∀ p∈P,0<p)
    (hcover : ∀ n∈Finset.Icc 1 K\V,∃ p∈P,p∣n)
    (hQ : ∀ p∈Q,p.Prime ∧ L≤p ∧ M<p*(K+1))
    (hsize : ∑ n∈Finset.Icc 1 K,A/n<L^(E+1))
    (hleft : ∀ i∈C,f i∈Q ∧ f i∣i)
    (hright : ∀ i∈C,g i∈Q ∧ g i∣i+1)
    (hF : ∀ p∈Q,(C.filter (fun i=>f i=p)).card≤K)
    (hG : ∀ p∈Q,(C.filter (fun i=>g i=p)).card≤K)
    (hc : 2*(((B+1)*2^(∑ p∈P,K/p))*E*K) < C.card)
    (hinterval : ∀ i : ℕ, i ∈ C → (∃ a : ℕ, a ∈ xs ∧ a ≤ i) ∧ (∃ b : ℕ, b ∈ xs ∧ i + 1 ≤ b)) : False := by
  let Bad := possibleBadPrimes Q (numeratorValues (Finset.Icc 1 K) A)
  have hbad : Bad.card≤((B+1)*2^(∑ p∈P,K/p))*E :=
    numerator_entropy_exception_bound K A D₀ B L E P V Q hA hD₀ hd hd₀ hB hP hcover
      (fun p hp=>⟨(hQ p hp).1,(hQ p hp).2.1⟩) hsize
  have hbadQ : Bad⊆Q := Finset.filter_subset _ _
  have hc' : 2*(Bad.card*K)<C.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K hbad)) hc
  obtain ⟨i,hi,hf,hg'⟩ := two_bad_label_survivor C Bad f g K
    (fun p hp=>hF p (hbadQ hp)) (fun p hp=>hG p (hbadQ hp)) hc'
  obtain ⟨hfQ,hfd⟩ := hleft i hi
  obtain ⟨hgQ,hgd⟩ := hright i hi
  rcases interior_pair_present xs i hg (hinterval i hi).1 (hinterval i hi).2 with h|h
  · exact hf (retained_high_prime_exception xs M K A (f i) Q hfQ (hQ _ hfQ).1 hg hpos hhi
      (hQ _ hfQ).2.2 he hA (fun c hc=>(hd c hc).2) ⟨i,h,hfd⟩)
  · exact hg' (retained_high_prime_exception xs M K A (g i) Q hgQ (hQ _ hgQ).1 hg hpos hhi
      (hQ _ hgQ).2.2 he hA (fun c hc=>(hd c hc).2) ⟨i+1,h,hgd⟩)

#print axioms entropy_contacts_exclude_list
end Erdos287
