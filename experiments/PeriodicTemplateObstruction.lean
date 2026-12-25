import AnchorPrimeForbidden
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- A retained template site that is a prime or twice a prime in
the forbidden upper band must be removed from any counterexample. -/
theorem forced_template_deletions (xs : List Nat) (M : Nat)
    (h : Counterexample xs) (hmax : ∀ d ∈ xs,d ≤ M)
    (T S : Finset Nat) (hST : S ⊆ T)
    (hS : ∀ d ∈ S, ∃ p : Nat, p.Prime ∧ 3<p ∧ M<3*p ∧ (d=p ∨ d=2*p)) :
    S.card ≤ (T \ xs.toFinset).card := by
  classical
  apply Finset.card_le_card
  intro d hd
  obtain ⟨p,hp,hp3,hM,hp'⟩ := hS d hd
  obtain ⟨hn1,hn2⟩ := prime_or_double_forbidden xs M p h hmax hp hM hp3
  apply Finset.mem_sdiff.mpr
  refine ⟨hST hd,?_⟩
  simp only [List.mem_toFinset]
  rcases hp' with rfl | rfl
  · exact hn1
  · exact hn2

/-- For a finite periodic gap-two template containing one of the two
adjacent classes 1,2, any supply of forbidden sites in each class gives
a lower bound on deletions, uniformly over the choice of the template.
Prime distribution supplies such sets externally. -/
theorem periodic_deletions (xs : List Nat) (M q : Nat)
    (h : Counterexample xs) (hmax : ∀ d ∈ xs,d ≤ M)
    (T S1 S2 : Finset Nat)
    (hcover : (∀ d ∈ S1, d % q = 1 % q → d ∈ T) ∨
              (∀ d ∈ S2, d % q = 2 % q → d ∈ T))
    (h1 : ∀ d ∈ S1, d % q = 1 % q)
    (h2 : ∀ d ∈ S2, d % q = 2 % q)
    (hforbid : ∀ d ∈ S1 ∪ S2, ∃ p : Nat, p.Prime ∧ 3<p ∧ M<3*p ∧ (d=p ∨ d=2*p)) :
    min S1.card S2.card ≤ (T \ xs.toFinset).card := by
  rcases hcover with hc | hc
  · apply (min_le_left _ _).trans
    exact forced_template_deletions xs M h hmax T S1
      (fun d hd => hc d hd (h1 d hd)) (fun d hd => hforbid d (Finset.mem_union_left _ hd))
  · apply (min_le_right _ _).trans
    exact forced_template_deletions xs M h hmax T S2
      (fun d hd => hc d hd (h2 d hd)) (fun d hd => hforbid d (Finset.mem_union_right _ hd))

/-- A genuinely periodic gap-two Boolean template retains class 1 or 2.
If both residue classes have enough forbidden sites in a prescribed
finite band, then every exact counterexample differs from the template
on at least that many sites. -/
theorem periodic_gap_mask_deletions (xs : List Nat) (M q : Nat)
    (h : Counterexample xs) (hmax : ∀ d ∈ xs,d ≤ M)
    (mask : Nat → Bool) (hgap : ∀ n, mask (n % q) = true ∨ mask ((n+1) % q) = true)
    (B S1 S2 : Finset Nat) (hB1 : S1 ⊆ B) (hB2 : S2 ⊆ B)
    (h1 : ∀ d ∈ S1, d % q = 1 % q)
    (h2 : ∀ d ∈ S2, d % q = 2 % q)
    (hforbid : ∀ d ∈ S1 ∪ S2, ∃ p : Nat, p.Prime ∧ 3<p ∧ M<3*p ∧ (d=p ∨ d=2*p)) :
    min S1.card S2.card ≤ ((B.filter fun d => mask (d % q)=true) \ xs.toFinset).card := by
  apply periodic_deletions xs M q h hmax _ S1 S2 _ h1 h2 hforbid
  rcases hgap 1 with hm | hm
  · left
    intro d hd he
    exact Finset.mem_filter.mpr ⟨hB1 hd,by rwa [he]⟩
  · right
    intro d hd he
    exact Finset.mem_filter.mpr ⟨hB2 hd,by rwa [he]⟩

#print axioms periodic_gap_mask_deletions
#print axioms forced_template_deletions
#print axioms periodic_deletions
end Erdos287
