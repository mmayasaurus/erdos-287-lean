module
public import SeparatorAntichain
@[expose] public section
namespace Erdos287

/-- A retained same-mass state cannot strictly dominate another retained
state. This is the antichain invariant after pruning. -/
def maskAntichain (S : List CutMaskState) : Prop :=
  S.Pairwise (fun x y=>¬maskSubsumes x y∧¬maskSubsumes y x)

theorem pruneInsert_preserves_antichain (s : CutMaskState) (L : List CutMaskState)
    (h : maskAntichain L) : maskAntichain (pruneInsert s L) := by
  unfold pruneInsert
  split
  · exact h
  next hn =>
    unfold maskAntichain at *
    apply List.pairwise_cons.mpr
    constructor
    · intro t ht
      have ht' := List.mem_filter.mp ht
      have hst : ¬maskSubsumes s t := by simpa using ht'.2
      have hts : ¬maskSubsumes t s := by
        intro he
        exact hn (List.any_eq_true.mpr ⟨t,ht'.1,decide_eq_true he⟩)
      exact ⟨hst,hts⟩
    · exact h.filter _

theorem pruneMaskStates_antichain (L : List CutMaskState) :
    maskAntichain (pruneMaskStates L) := by
  induction L with
  | nil=>simp [pruneMaskStates,maskAntichain]
  | cons s L ih=>exact pruneInsert_preserves_antichain s _ ih

#print axioms pruneMaskStates_antichain
end Erdos287
