import HighMaskMinimal
open scoped BigOperators
namespace Erdos287

/-- Passing masks nested by inclusion admit restoration of any
    zero-sum portion of their difference; all restored masks remain
    gap-safe. -/
theorem nested_mask_difference_zero {R : Type*} {G : R→Type*}
    [∀ r,AddCommGroup (G r)]
    (S T : Finset ℕ) (w : (r:R)→ℕ→G r) (t : (r:R)→G r)
    (hST:S⊆T) (hS:∀ r,∑ n∈S,w r n=t r)
    (hT:∀ r,∑ n∈T,w r n=t r) :
    ∀ r,∑ n∈T\S,w r n=0 := by
  intro r
  have h := Finset.sum_sdiff (f:=w r) hST
  rw [hS r,hT r] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

theorem nested_restoration_passes {R : Type*} {G : R→Type*}
    [∀ r,AddCommGroup (G r)]
    (S T H : Finset ℕ) (a b : ℕ)
    (w : (r:R)→ℕ→G r) (t : (r:R)→G r)
    (hST:S⊆T) (hH:H⊆T\S) (hg:gapSafe S a b)
    (hS:∀ r,∑ n∈S,w r n=t r)
    (hz:∀ r,∑ n∈H,w r n=0) :
    S⊆S∪H ∧ S∪H⊆T ∧ gapSafe (S∪H) a b ∧
      ∀ r,∑ n∈S∪H,w r n=t r := by
  have hd : Disjoint S H := Finset.disjoint_left.mpr (fun n hn hh=>(Finset.mem_sdiff.mp (hH hh)).2 hn)
  refine ⟨Finset.subset_union_left,Finset.union_subset hST (hH.trans Finset.sdiff_subset),?_,?_⟩
  · refine ⟨Finset.mem_union_left _ hg.1,Finset.mem_union_left _ hg.2.1,?_⟩
    intro i hi hb
    exact (hg.2.2 i hi hb).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
  · intro r
    rw [Finset.sum_union hd,hS r,hz r,add_zero]

/-- When all other rows vanish on H, a local zero-sum block suffices
    to restore all rows at once. -/
theorem nested_single_row_restore {R : Type*} [DecidableEq R]
    {G : R→Type*} [∀ r,AddCommGroup (G r)]
    (S T H : Finset ℕ) (a b : ℕ)
    (w : (r:R)→ℕ→G r) (t : (r:R)→G r)
    (r:R) (hST:S⊆T) (hH:H⊆T\S) (hg:gapSafe S a b)
    (hS:∀ r,∑ n∈S,w r n=t r)
    (hother:∀ s≠r,∀ n∈H,w s n=0)
    (hz:∑ n∈H,w r n=0) :
    S⊆S∪H ∧ S∪H⊆T ∧ gapSafe (S∪H) a b ∧
      ∀ s,∑ n∈S∪H,w s n=t s := by
  apply nested_restoration_passes S T H a b w t hST hH hg hS
  intro s
  by_cases h:s=r
  · subst s
    exact hz
  · exact Finset.sum_eq_zero (hother s h)

#print axioms nested_mask_difference_zero
#print axioms nested_restoration_passes
#print axioms nested_single_row_restore
end Erdos287
