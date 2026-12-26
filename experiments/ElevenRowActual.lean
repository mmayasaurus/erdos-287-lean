import NestedMaskDisconnected
open scoped BigOperators
namespace Erdos287

def rowMaskAt (S : Finset ℕ) : Finset (Fin 4) :=
    Finset.univ.filter (fun i=>33+11*i.val∈S)

def elevenBase : Finset ℕ :=
    ((Finset.Icc 22 67).filter (fun n=>n%11≠0))∪{22}

def elevenMask (X : Finset (Fin 4)) : Finset ℕ :=
    elevenBase ∪ X.image (fun i=>33+11*i.val)

theorem eleven_geometry_all_masks : ∀ X : Finset (Fin 4),
    elevenMask X⊆Finset.Icc 22 67 ∧ gapSafe (elevenMask X) 22 67 := by
  intro X
  have hbase : elevenBase⊆Finset.Icc 22 67 := by decide +kernel
  have hg : gapSafe elevenBase 22 67 := by
    refine ⟨by decide +kernel,by decide +kernel,?_⟩
    intro i hi hj
    interval_cases i <;> decide +kernel
  have hX : X.image (fun i=>33+11*i.val)⊆Finset.Icc 22 67 := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    have h := i.isLt
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  exact ⟨Finset.union_subset hbase hX,
    ⟨Finset.mem_union_left _ hg.1,Finset.mem_union_left _ hg.2.1,
      fun i hi hj=>(hg.2.2 i hi hj).imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩⟩

theorem eleven_actual_masks :
    rowMaskAt (elevenMask rowA)=rowA ∧ rowMaskAt (elevenMask rowB)=rowB ∧
    passingElevenRow (rowMaskAt (elevenMask rowA)) ∧
    passingElevenRow (rowMaskAt (elevenMask rowB)) := by decide +kernel

theorem rowMaskAt_mono {S T : Finset ℕ} (h:S⊆T) : rowMaskAt S⊆rowMaskAt T := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h (Finset.mem_filter.mp hi).2⟩

/-- The actual 22..67 masks are separated in any chain of locally
    passing masks joined by pure inclusion steps. -/
theorem eleven_mask_step_preserves_row (S T : Finset ℕ)
    (hS:passingElevenRow (rowMaskAt S)) (hT:passingElevenRow (rowMaskAt T))
    (hc:S⊆T ∨ T⊆S) : rowMaskAt S=rowMaskAt T := by
  apply eleven_row_no_monotone_step _ _ hS hT
  exact hc.imp rowMaskAt_mono rowMaskAt_mono

#print axioms eleven_geometry_all_masks
#print axioms eleven_actual_masks
#print axioms eleven_mask_step_preserves_row
end Erdos287
