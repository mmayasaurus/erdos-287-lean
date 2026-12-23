module
public import DisjointPrimePairMatching
@[expose] public section
namespace Erdos287
open Finset
/-- The combinatorial consequence needed to close the gap rule:
for every prime-disjoint candidate pair, good labels imply the
associated neighboring sites are both absent. More pairs than
exceptions then contradict the gap rule. -/
theorem omission_matching_conflict (C E : Finset ℕ) (f g : ℕ→ℕ)
    (b : ℕ→Bool)
    (hf : Set.InjOn f (↑C:Set ℕ)) (hg : Set.InjOn g (↑C:Set ℕ))
    (hcross : ∀ n∈C,∀ m∈C,f n≠g m)
    (hC : E.card<C.card)
    (hgap : ∀ n∈C,b n=true ∨ b (n+1)=true)
    (hleft : ∀ n∈C,f n∉E → b n=false)
    (hright : ∀ n∈C,g n∉E → b (n+1)=false) : False := by
  obtain ⟨n,hn,hf',hg'⟩ := matching_survives_bad_labels C E f g hf hg hcross hC
  have hl := hleft n hn hf'
  have hr := hright n hn hg'
  have h := hgap n hn
  simp [hl,hr] at h

#print axioms omission_matching_conflict
end Erdos287
