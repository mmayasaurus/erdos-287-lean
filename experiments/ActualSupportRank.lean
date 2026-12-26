import SupportRationalTransfer
import SeparatorRankBudget
open scoped BigOperators
namespace Erdos287

/-- An external bound on the S-unit solution menu gives a necessary
    support density bound for the actual ordered gap-two list.
    The entire transfer is Lean checked; no analytic S-unit count
    is asserted as an axiom. -/
theorem gap_list_supported_rank (xs : List ℕ) (S : Finset ℕ)
    (P : ℕ→Bool) (V : Finset (ℚ×ℚ))
    (hg:smallGaps xs) (hpos:∀ n∈xs,0<n)
    (hs:∀ n,P n=true→supportedNat S n)
    (hV:∀ x y : ℚ, supportedRat (insert 2 S) x→
      supportedRat (insert 2 S) y→x+y=1→(x,y)∈V) :
    2*trueCount (xs.map P)≤xs.length+2*V.card+1 := by
  classical
  let Q := ((neighborPairs xs).filter (fun p=>P p.1&&P p.2)).toFinset
  have hQ:∀ p∈Q,p.1<p.2 ∧ p.2≤p.1+2 := by
    intro p hp
    exact neighbor_pairs_range xs hg p (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
  have hmenu:∀ p∈Q,(unitPairCode p).2∈V := by
    intro p hp
    have hh := List.mem_filter.mp (List.mem_toFinset.mp hp)
    have htrue : P p.1=true ∧ P p.2=true := by simpa using hh.2
    have hr := hQ p hp
    have hmem := neighbor_pairs_mem xs p hh.1
    have h := actual_neighbor_rational_support S p.1 p.2 (hpos _ hmem.1)
      hr.1 hr.2 (hs _ htrue.1) (hs _ htrue.2)
    have he : ((unitPairCode p).2.1,(unitPairCode p).2.2)=(unitPairCode p).2 := by cases (unitPairCode p).2; rfl
    rw [←he]
    exact hV _ _ h.1 h.2.1 h.2.2
  have hc := unit_pair_menu_budget Q V hQ hmenu
  have hb := actual_support_pair_budget xs P Q hg (by
    intro p hp h1 h2
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hp,by simp [h1,h2]⟩))
  omega

#print axioms gap_list_supported_rank
end Erdos287
