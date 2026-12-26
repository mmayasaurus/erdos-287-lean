import FrozenClosePairs
open scoped BigOperators
/-- Mark both endpoints of every adjacent pair of free divisors. -/
def adjacentCore (T : Finset ℕ) : Finset ℕ :=
  (T.filter (fun n=>n+1∈T)) ∪ (T.filter (fun n=>n+1∈T)).image (fun n=>n+1)

theorem adjacentCore_subset (T : Finset ℕ) : adjacentCore T⊆T := by
  classical
  intro n hn
  rcases Finset.mem_union.mp hn with h|h
  · exact (Finset.mem_filter.mp h).1
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hj).2
#print axioms adjacentCore_subset

/-- Removing the core leaves isolated free sites. -/
theorem adjacentCore_independent (T : Finset ℕ) :
    ∀ n∈T\adjacentCore T,n+1∉T\adjacentCore T := by
  classical
  intro n hn hm
  obtain ⟨hnT,hnc⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨hmT,hmc⟩ := Finset.mem_sdiff.mp hm
  exact hnc (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnT,hmT⟩))
#print axioms adjacentCore_independent

/-- The core has at most 2C elements, regardless of the scale. -/
theorem adjacentCore_card (T : Finset ℕ) (B a C : ℕ)
    (hB : 0<B) (ha : 0<a) (hBC : B≤C*a*a)
    (hT : ∀ n∈T,a≤n ∧ n∣B) :
    (adjacentCore T).card≤2*C := by
  classical
  let P := T.filter (fun n=>n+1∈T)
  have hp := close_divisor_pairs_bound T B a C 1 hB ha (by decide) hBC hT
  have hi : (P.image (fun n=>n+1)).card≤P.card := Finset.card_image_le
  have hu := Finset.card_union_le P (P.image fun n=>n+1)
  change P.card≤C*1 at hp
  change (P∪P.image (fun n=>n+1)).card≤2*C
  omega
#print axioms adjacentCore_card
