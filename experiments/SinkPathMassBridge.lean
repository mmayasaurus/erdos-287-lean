import SinkStepBudget
import MixedSCCMassStep
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 4000000

/-- Adding a disjoint set of labels is exactly a fresh mixed move
    from the previously transformed mask. -/
theorem mixed_move_disjoint_step {I:Type*} [DecidableEq I]
    (A B:Finset ℕ) (label:ℕ→I) (C S:Finset I)
    (hd:Disjoint C S) :
    mixedMask (mixedMask A B (mixedBlockSites A B label C)) B
      (mixedBlockSites A B label S)=
    mixedMask A B (mixedBlockSites A B label (C∪S)) := by
  ext n
  simp only [mixedMask,mixedBlockSites,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_filter]
  have h : ¬(label n∈C ∧ label n∈S) := fun h=>Finset.disjoint_left.mp hd h.1 h.2
  by_cases ha:n∈A <;> by_cases hb:n∈B <;> by_cases hc:label n∈C <;> by_cases hs:label n∈S <;> simp_all

theorem mixed_mask_subset_union (A B F:Finset ℕ) :
    mixedMask A B F⊆A∪B := by
  intro n hn
  rcases Finset.mem_union.mp hn with hn|hn
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hn).1
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hn).1).1

/-- A bound on the number of sites moved by a sink step gives an
    exact mass-step bound, even after previous changes. -/
theorem sink_mass_step {I:Type*} [DecidableEq I]
    (A B:Finset ℕ) (label:ℕ→I) (C S:Finset I) (a:ℕ)
    (ha:0<a) (hA:∀ n∈A,a≤n) (hB:∀ n∈B,a≤n)
    (hd:Disjoint C S) :
    |(∑ n∈mixedMask A B (mixedBlockSites A B label (C∪S)),(1:ℚ)/n)-
      (∑ n∈mixedMask A B (mixedBlockSites A B label C),(1:ℚ)/n)|≤
      ((mixedBlockSites A B label S).card:ℚ)/a := by
  rw [←mixed_move_disjoint_step A B label C S hd]
  exact mixed_mass_step_bound _ B _ a ha
    (fun n hn=>(Finset.mem_union.mp (mixed_mask_subset_union A B _ hn)).elim (hA n) (hB n)) hB

/-- A finite path with bounded jumps crosses any intermediate target
    within the same tolerance. Monotonicity is not necessary. -/
theorem bounded_path_crossing {I:Type*} [DecidableEq I]
    (U:Finset I) (edge:I→I→Prop) (f:Finset I→ℚ) (δ z:ℚ)
    (hδ:0≤δ) (C:Finset I) (L:List (Finset I))
    (hpath:SinkPath U edge C L)
    (hC:f C≤z) (hU:z≤f U)
    (hstep:∀ C' S:Finset I,C'⊆U→S⊆U\C'→S∈L→|f (C'∪S)-f C'|≤δ)
    (hclosed:EdgeClosed edge C) (hCU:C⊆U) :
    ∃ V⊆U,EdgeClosed edge V ∧ |f V-z|≤δ := by
  induction hpath with
  | done =>
    refine ⟨U,Finset.Subset.rfl,hclosed,?_⟩
    have he:f U=z:=le_antisymm hC hU
    rw [he,sub_self,abs_zero]; exact hδ
  | @step C S tail hS hne hcl hreach htail ih =>
    by_cases hcross:z≤f (C∪S)
    · refine ⟨C∪S,Finset.union_subset hCU (hS.trans Finset.sdiff_subset),hcl,?_⟩
      have hh := hstep C S hCU hS (List.mem_cons_self)
      rw [abs_le] at hh ⊢
      constructor <;> linarith
    · apply ih (le_of_not_ge hcross) _ hcl (Finset.union_subset hCU (hS.trans Finset.sdiff_subset))
      intro C' S' hC' hS' hmem
      exact hstep C' S' hC' hS' (List.mem_cons_of_mem _ hmem)

#print axioms mixed_move_disjoint_step
#print axioms mixed_mask_subset_union
#print axioms sink_mass_step
#print axioms bounded_path_crossing
end Erdos287
