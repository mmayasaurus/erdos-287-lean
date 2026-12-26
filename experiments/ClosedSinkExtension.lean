import SinkReachability
open scoped BigOperators
namespace Erdos287

/-- From a closed set C below the available universe U, one can add
    a nonempty remaining sink SCC while keeping the new set closed.
    Edges need only preserve the finite universe. -/
theorem closed_sink_extension {I:Type*} [DecidableEq I]
    (U C:Finset I) (edge:I→I→Prop)
    (hCU:C⊆U) (hC:EdgeClosed edge C)
    (hU:EdgeClosed edge U) (hne:C≠U) :
    ∃ S⊆U\C,S.Nonempty ∧ EdgeClosed edge (C∪S) ∧
      (∀ u∈S,∀ v∈S,Relation.ReflTransGen (remainingEdge (U\C) edge) u v) ∧
      C.card<(C∪S).card := by
  classical
  have hV : (U\C).Nonempty := by
    by_contra! h
    apply hne
    apply Finset.Subset.antisymm hCU
    intro u hu
    by_contra hn
    have hm := Finset.mem_sdiff.mpr ⟨hu,hn⟩
    rw [h] at hm
    exact Finset.notMem_empty u hm
  obtain ⟨S,hS,hsn,hclosed,hreach⟩ := minimum_reachability_sink (U\C) edge hV
  have hd : Disjoint C S := Finset.disjoint_left.mpr
    (fun u hu hs=>(Finset.mem_sdiff.mp (hS hs)).2 hu)
  refine ⟨S,hS,hsn,?_,hreach,?_⟩
  · intro u v hu he
    rcases Finset.mem_union.mp hu with hu|hu
    · exact Finset.mem_union_left _ (hC u v hu he)
    · have hvU := hU u v (Finset.mem_sdiff.mp (hS hu)).1 he
      by_cases hv:v∈C
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ (hclosed u hu v (Finset.mem_sdiff.mpr ⟨hvU,hv⟩) he)
  · rw [Finset.card_union_of_disjoint hd]
    have hp := Finset.card_pos.mpr hsn
    omega

/-- The sequence of sink extensions can be constructed by
    strict cardinality descent. It terminates with exactly U. -/
inductive SinkPath {I:Type*} [DecidableEq I] (U:Finset I) (edge:I→I→Prop) :
    Finset I→List (Finset I)→Prop
  | done : SinkPath U edge U []
  | step {C S:Finset I} {tail:List (Finset I)} :
      S⊆U\C→S.Nonempty→EdgeClosed edge (C∪S)→
      (∀ u∈S,∀ v∈S,Relation.ReflTransGen (remainingEdge (U\C) edge) u v)→
      SinkPath U edge (C∪S) tail→SinkPath U edge C (S::tail)

theorem sink_path_exists {I:Type*} [DecidableEq I]
    (U:Finset I) (edge:I→I→Prop) (hU:EdgeClosed edge U) :
    ∀ C⊆U,EdgeClosed edge C→∃ L,SinkPath U edge C L := by
  classical
  intro C hCU hC
  induction hmeasure : U.card-C.card using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    by_cases he:C=U
    · subst C
      exact ⟨[],SinkPath.done⟩
    · obtain ⟨S,hS,hsn,hclosed,hreach,hcard⟩ := closed_sink_extension U C edge hCU hC hU he
      have hSU : C∪S⊆U := Finset.union_subset hCU (hS.trans Finset.sdiff_subset)
      have hcU := Finset.card_le_card hSU
      obtain ⟨L,hL⟩ := ih (U.card-(C∪S).card) (by omega) (C:=C∪S) hSU hclosed rfl
      exact ⟨S::L,SinkPath.step hS hsn hclosed hreach hL⟩

#print axioms closed_sink_extension
#print axioms sink_path_exists
end Erdos287
