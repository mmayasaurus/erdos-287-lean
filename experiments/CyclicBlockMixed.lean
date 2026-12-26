import ClosedSinkExtension
open scoped BigOperators
namespace Erdos287

/-- Any genuine nontrivial strongly connected block has both an
    outgoing deletion witness and an incoming restoration witness.
    Pure-sign blocks cannot lie in any nontrivial directed cycle. -/
theorem mixed_edge_outgoing (A B:Finset ℕ) {I:Type*} (label:ℕ→I) (u v:I)
    (h:blockEdge A B label u v) :
    ∃ n∈A\B,label n=u := by
  obtain ⟨t,ht,r,hr,ha,hu,hv⟩ := h
  exact ⟨t,ht,hu⟩

theorem mixed_edge_incoming (A B:Finset ℕ) {I:Type*} (label:ℕ→I) (u v:I)
    (h:blockEdge A B label u v) :
    ∃ n∈B\A,label n=v := by
  obtain ⟨t,ht,r,hr,ha,hu,hv⟩ := h
  exact ⟨r,hr,hv⟩

/-- If distinct blocks are mutually reachable, each is a mixed
    block. This phrasing does not require graph library SCC objects. -/
theorem reachable_mixed_block (A B:Finset ℕ) {I:Type*} (label:ℕ→I)
    {u v:I} (hne:u≠v)
    (h1:Relation.ReflTransGen (blockEdge A B label) u v)
    (h2:Relation.ReflTransGen (blockEdge A B label) v u) :
    (∃ n∈A\B,label n=u) ∧ (∃ n∈B\A,label n=u) := by
  have hout : ∃ z,blockEdge A B label u z := by
    rcases h1.cases_head with he|⟨z,hz,_⟩
    · exact (hne he).elim
    · exact ⟨z,hz⟩
  have hin : ∃ z,blockEdge A B label z u := by
    cases h2 with
    | refl=>exact (hne rfl).elim
    | tail hp he=> exact ⟨_,he⟩
  obtain ⟨x,hx⟩ := hout
  obtain ⟨y,hy⟩ := hin
  exact ⟨mixed_edge_outgoing A B label u x hx,mixed_edge_incoming A B label y u hy⟩

/-- Distinct cyclic block labels require distinct removed and
    added sites, so their number is bounded by either signed side. -/
theorem cyclic_block_count {I:Type*} [DecidableEq I]
    (A B:Finset ℕ) (label:ℕ→I) (C:Finset I)
    (h:∀ u∈C,∃ v,u≠v ∧
      Relation.ReflTransGen (blockEdge A B label) u v ∧
      Relation.ReflTransGen (blockEdge A B label) v u) :
    C.card≤(A\B).card ∧ C.card≤(B\A).card := by
  classical
  have hmix : ∀ u∈C,(∃ n∈A\B,label n=u)∧(∃ n∈B\A,label n=u) := by
    intro u hu
    obtain ⟨v,hne,h1,h2⟩ := h u hu
    exact reachable_mixed_block A B label hne h1 h2
  have hR : C⊆(A\B).image label := by
    intro u hu
    obtain ⟨n,hn,he⟩ := (hmix u hu).1
    exact Finset.mem_image.mpr ⟨n,hn,he⟩
  have hA : C⊆(B\A).image label := by
    intro u hu
    obtain ⟨n,hn,he⟩ := (hmix u hu).2
    exact Finset.mem_image.mpr ⟨n,hn,he⟩
  exact ⟨(Finset.card_le_card hR).trans Finset.card_image_le,
    (Finset.card_le_card hA).trans Finset.card_image_le⟩

#print axioms reachable_mixed_block
#print axioms cyclic_block_count
end Erdos287
