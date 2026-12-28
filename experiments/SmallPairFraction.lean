import SparseReserveFineSupply
open scoped BigOperators
namespace Erdos287
/-- The pair reserve may have arbitrarily small fixed density,
not just the default one-eighth of the safe reserve density. -/
theorem sparse_reserve_small_pair_fraction (S:Finset ℕ) (M D F r:ℕ)
    (hD:0<D) (hF:8*D≤F) (hr:0<r) (hM:16*D*r≤M)
    (hS:∀ d∈S,d≤M)(hdense:D*S.card≥M):
    ∃ E:Finset (ℕ×ℕ),
      (∀ z∈E,z.1∈S∧z.2∈S∧z.1+r≤z.2∧z.2-z.1<16*D*r) ∧
      (↑E:Set (ℕ×ℕ)).PairwiseDisjoint (fun z=>({z.1,z.2}:Finset ℕ)) ∧
      E.card=M/F ∧
      (S\pairVertices E).card≥M/(2*D) := by
  obtain ⟨E,hE,hdis,hcard,hcoarse⟩:=sparse_reserve_fine_supply S M D r hD hr hM hS hdense
  have hF0:0<F:=(show 0<8*D by positivity).trans_le hF
  have hcount:M/F≤E.card:=by rw [hcard];exact Nat.div_le_div_left hF (by positivity)
  obtain ⟨J,hJ,hJc⟩:=Finset.exists_subset_card_eq hcount
  have hV:pairVertices J⊆pairVertices E:=by
    intro d hd
    obtain ⟨q,hq,hd'⟩:=Finset.mem_biUnion.mp hd
    exact Finset.mem_biUnion.mpr ⟨q,hJ hq,hd'⟩
  have he:S\pairVertices E⊆S\pairVertices J:=fun d hd=>Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hd).1,fun h=>(Finset.mem_sdiff.mp hd).2 (hV h)⟩
  exact ⟨J,fun q hq=>hE q (hJ hq),fun x hx y hy hne=>hdis (hJ hx) (hJ hy) hne,hJc,hcoarse.trans (Finset.card_le_card he)⟩
#print axioms sparse_reserve_small_pair_fraction
end Erdos287
