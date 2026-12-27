import HaloChainExact
open scoped BigOperators
namespace Erdos287

/-- The two endpoint anchors are counted separately only if they
aren't already in the halo. Exact disjoint accounting is necessary
when neighboring forced omissions approach the endpoints. -/
theorem halo_anchor_mass_lower (O S E:Finset ℕ) (a b:ℕ) (ha:0<a)
    (hg:gapSafe S a b) (hO:∀ n∈O,a<n∧n<b∧n∉S) (hE:E⊆S):
    (∑ n∈O,(1:ℚ)/(n+1:ℕ))+(∑ n∈haloStarts O,(1:ℚ)/(n-1:ℕ))+
      gridMass (E\omissionHalo O)≤gridMass S:=by
  have hpos:∀ n∈O,2≤n:=fun n hn=>by have :=hO n hn;omega
  rw [←halo_chain_weight O hpos (fun n=>(1:ℚ)/n)]
  unfold gridMass
  have hd:Disjoint (omissionHalo O) (E\omissionHalo O):=Finset.disjoint_sdiff
  rw [←Finset.sum_union hd]
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.union_subset (halo_forced_subset O S a b hg hO) (Finset.sdiff_subset.trans hE))
  intro n hn _
  positivity

/-- A gap-safe set with a forced omission has exactly |O|+|starts|
distinct forced halo sites, and the halo lies in the selected set. -/
theorem halo_start_count_lower (O S:Finset ℕ) (a b:ℕ) (ha:0<a)
    (hg:gapSafe S a b) (hO:∀ n∈O,a<n∧n<b∧n∉S):
    O.card+(haloStarts O).card≤S.card:=by
  rw [←halo_chain_card O (fun n hn=>by have :=hO n hn;omega)]
  exact Finset.card_le_card (halo_forced_subset O S a b hg hO)

theorem halo_fixture_card :
    (omissionHalo ({5,7,13,17,19}:Finset ℕ)).card=8 ∧
    (haloStarts ({5,7,13,17,19}:Finset ℕ)).card=3:=by decide +kernel

#print axioms halo_anchor_mass_lower
#print axioms halo_start_count_lower
#print axioms halo_fixture_card
end Erdos287
