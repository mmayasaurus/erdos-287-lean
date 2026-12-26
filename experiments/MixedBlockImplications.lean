import MixedGapClosure
open scoped BigOperators
namespace Erdos287

/-- Sites that differ between the two masks are assigned one block
    label. A set of block labels specifies a simultaneous move. -/
def mixedBlockSites {I : Type*} [DecidableEq I]
    (A B : Finset ℕ) (label : ℕ→I) (C : Finset I) : Finset ℕ :=
  ((A\B)∪(B\A)).filter (fun n=>label n∈C)

def blockEdge {I : Type*} (A B : Finset ℕ) (label : ℕ→I) (u v : I) : Prop :=
    ∃ t∈A\B,∃ r∈B\A,adjacentSites t r ∧ label t=u ∧ label r=v

def EdgeClosed {I : Type*} (edge : I→I→Prop) (C : Finset I) : Prop :=
    ∀ u v,u∈C→edge u v→v∈C

/-- The contracted block graph is exactly the gap-feasibility test
    on simultaneous moves, including directed cycles. -/
theorem mixed_block_gap_iff {I : Type*} [DecidableEq I]
    (A B : Finset ℕ) (a b : ℕ) (label : ℕ→I) (C : Finset I)
    (hA:gapSafe A a b) (hB:gapSafe B a b)
    (hAI:A⊆Finset.Icc a b) (hBI:B⊆Finset.Icc a b) :
    gapSafe (mixedMask A B (mixedBlockSites A B label C)) a b ↔
      EdgeClosed (blockEdge A B label) C := by
  classical
  rw [mixed_gap_iff A B _ a b hA hB hAI hBI]
  constructor
  · intro h u v hu he
    obtain ⟨t,ht,r,hr,had,htu,hrv⟩ := he
    have htC : t∈mixedBlockSites A B label C :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ht,htu ▸ hu⟩
    have hrC := h t ht r hr had htC
    have hh := (Finset.mem_filter.mp hrC).2
    exact hrv ▸ hh
  · intro h t ht r hr had htF
    have htC := (Finset.mem_filter.mp htF).2
    have hrC := h (label t) (label r) htC ⟨t,ht,r,hr,had,rfl,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hr,hrC⟩

/-- Reachability propagates inclusion; members of any strongly connected
    component must be flipped together. -/
theorem closed_reachable {I : Type*} {edge:I→I→Prop} {C:Finset I}
    (h:EdgeClosed edge C) {u v:I}
    (hu:u∈C) (hp:Relation.ReflTransGen edge u v) : v∈C := by
  induction hp with
  | refl=>exact hu
  | tail _ he ih=>exact h _ _ ih he

theorem closed_scc_equiv {I : Type*} {edge:I→I→Prop} {C:Finset I}
    (h:EdgeClosed edge C) {u v:I}
    (huv:Relation.ReflTransGen edge u v) (hvu:Relation.ReflTransGen edge v u) :
    u∈C↔v∈C :=
  ⟨fun hu=>closed_reachable h hu huv,fun hv=>closed_reachable h hv hvu⟩

/-- Unions of implication-closed move families are closed, making
    reverse-DAG accumulation safe whenever local blocks satisfy closure. -/
theorem closed_union {I : Type*} [DecidableEq I] {edge:I→I→Prop}
    {C D:Finset I} (hC:EdgeClosed edge C) (hD:EdgeClosed edge D) :
    EdgeClosed edge (C∪D) := by
  intro u v hu he
  exact (Finset.mem_union.mp hu).elim
    (fun h=>Finset.mem_union_left _ (hC u v h he))
    (fun h=>Finset.mem_union_right _ (hD u v h he))

#print axioms mixed_block_gap_iff
#print axioms closed_reachable
#print axioms closed_scc_equiv
#print axioms closed_union
end Erdos287
