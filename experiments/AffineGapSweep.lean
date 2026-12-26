import AffineSharedGrid
open scoped BigOperators
namespace Erdos287
def affineGapSweep (a M:ℕ) (rows:List (Finset ℕ)) (st:Finset ℕ × Finset ℕ) :=
  rows.foldl (fun st R=>affineGapStep a M R st) st

theorem affine_gap_sweep_safe (S:Finset ℕ) (a M:ℕ) (rows:List (Finset ℕ)) (st:Finset ℕ × Finset ℕ)
    (hF:st.1⊆S) (hI:S⊆st.2) (hs:gridMass S=1) (hg:gapSafe S a M) :
    (affineGapSweep a M rows st).1⊆S ∧ S⊆(affineGapSweep a M rows st).2 := by
  induction rows generalizing st with
  | nil=>exact ⟨hF,hI⟩
  | cons R rows ih=>
    have h:=affine_gap_step_safe S a M R st hF hI hs hg
    exact ih _ h.1 h.2

theorem affine_gap_sweep_inconsistent (S:Finset ℕ) (a M:ℕ) (rows:List (Finset ℕ)) (st:Finset ℕ × Finset ℕ)
    (hF:st.1⊆S) (hI:S⊆st.2) (hs:gridMass S=1) (hg:gapSafe S a M)
    (hbad:¬(affineGapSweep a M rows st).1⊆(affineGapSweep a M rows st).2) : False :=
  hbad ((affine_gap_sweep_safe S a M rows st hF hI hs hg).1.trans
    (affine_gap_sweep_safe S a M rows st hF hI hs hg).2)

/-- Whenever a row menu is nonempty, or under any actual solution, the required set grows.
The allowed set shrinks provided the newly required sites were already allowed. -/
theorem affine_gap_step_grows (a M:ℕ) (R:Finset ℕ) (st:Finset ℕ × Finset ℕ) :
    st.1⊆(affineGapStep a M R st).1 := by
  intro n hn
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hn)

theorem affine_gap_step_shrinks (a M:ℕ) (R:Finset ℕ) (st:Finset ℕ × Finset ℕ)
    (hF:st.1⊆st.2) (hg:gapRequired st.2 a M⊆st.2) :
    (affineGapStep a M R st).2⊆st.2 := by
  classical
  let F:=st.1∪gapRequired st.2 a M
  have hF':F⊆st.2:=Finset.union_subset hF hg
  change affineAllowed F st.2 R⊆st.2
  intro n hn
  rcases Finset.mem_union.mp hn with h|h
  · rcases Finset.mem_union.mp h with h|h
    · exact hF' h
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
  · obtain ⟨A,hA,hnA⟩:=Finset.mem_biUnion.mp h
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1) hnA)).1).1

#print axioms affine_gap_sweep_inconsistent
#print axioms affine_gap_step_shrinks
end Erdos287
