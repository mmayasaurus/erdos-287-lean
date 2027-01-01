import XingModPropagation
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The propagated pin set never shrinks and the domain never grows. -/
theorem xing_mod_propagate_monotone (P U:Finset ℕ) (a Y M J:ℕ):
    P⊆(xingModPropagate P U a Y M J).1 ∧ (xingModPropagate P U a Y M J).2⊆U := by
  unfold xingModPropagate
  exact ⟨Finset.subset_union_left.trans Finset.subset_union_left,Finset.filter_subset _ _⟩

/-- When all pins lie in the domain, each productive round reduces
the number of undecided positions. This gives a finite stopping
criterion independent of the number of arithmetic rows. -/
theorem xing_mod_propagate_progress (P U:Finset ℕ) (a Y M J:ℕ)
    (hPU:P⊆U) (hnew:(xingModPropagate P U a Y M J).1⊆(xingModPropagate P U a Y M J).2)
    (hchange:xingModPropagate P U a Y M J≠(P,U)):
    ((xingModPropagate P U a Y M J).2\(xingModPropagate P U a Y M J).1).card < (U\P).card := by
  let Q:=(xingModPropagate P U a Y M J).1
  let V:=(xingModPropagate P U a Y M J).2
  obtain ⟨hPQ,hVU⟩:=xing_mod_propagate_monotone P U a Y M J
  have hPcard:=Finset.card_le_card hPQ
  have hVcard:=Finset.card_le_card hVU
  have hdiff:Q≠P∨V≠U:=by
    by_contra! h
    exact hchange (Prod.ext h.1 h.2)
  change (V\Q).card<(U\P).card
  rw [Finset.card_sdiff_of_subset hnew,Finset.card_sdiff_of_subset hPU]
  rcases hdiff with h|h
  · have hstrict:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hPQ,Ne.symm h⟩)
    have hQV:=Finset.card_le_card hnew
    omega
  · have hstrict:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hVU,h⟩)
    have hQV:=Finset.card_le_card hnew
    omega

#print axioms xing_mod_propagate_monotone
#print axioms xing_mod_propagate_progress
end Erdos287
