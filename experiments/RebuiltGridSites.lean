import RebuiltGridData
import RebuiltGridHigh
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem rb_547_H : 547∉rbH := by simp [rbH]
theorem rb_547_O : 547∉rbO := by simp (config := { maxSteps := 1000000 }) [rbO]
theorem rb_1094_H : 1094∉rbH := by simp [rbH]
theorem rb_1094_O : 1094∉rbO := by simp (config := { maxSteps := 1000000 }) [rbO]
theorem rb_547_P : 547∉rbP := by simp [rbP]
theorem rb_1094_P : 1094∉rbP := by simp [rbP]
theorem rb_U_sub : ∀ z∈rbPairs.toFinset,rbU z⊆rbP := by decide +kernel
theorem rb_mem_base_of (d:ℕ) (hd:350≤d∧d≤1600) (hh:d∉rbH) (ho:d∉rbO) (hp:d∉rbP) : d∈rbBase := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr hd,?_⟩,?_⟩
  · intro h
    exact (Finset.mem_union.mp h).elim hh ho
  · intro h
    obtain ⟨z,hz,hd⟩ := Finset.mem_biUnion.mp h
    exact hp (rb_U_sub z hz hd)
theorem rb_547_mem : 547∈rbBase := rb_mem_base_of 547 (by decide) rb_547_H rb_547_O rb_547_P
theorem rb_1094_mem : 1094∈rbBase := rb_mem_base_of 1094 (by decide) rb_1094_H rb_1094_O rb_1094_P
#print axioms rb_547_mem
#print axioms rb_1094_mem
end Erdos287
