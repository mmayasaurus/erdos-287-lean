import MixedBlockArithmetic
open scoped BigOperators
namespace Erdos287

/-- Two gap-safe masks on [10,15] whose mixed changes depend on one
    another in both directions. The cycle is caused by opposite
    adjacent contacts and is not a site-level cycle. -/
def cycleMaskA : Finset ℕ := {10,11,13,15}
def cycleMaskB : Finset ℕ := {10,12,14,15}
def cycleLab (n : ℕ) : Bool := n=11 || n=14

theorem cycle_masks_valid :
    gapSafe cycleMaskA 10 15 ∧ gapSafe cycleMaskB 10 15 := by
  constructor <;> refine ⟨by decide +kernel,by decide +kernel,?_⟩ <;>
    intro i hi hb <;> interval_cases i <;> decide +kernel

theorem cycle_two_edges :
    blockEdge cycleMaskA cycleMaskB cycleLab true false ∧
    blockEdge cycleMaskA cycleMaskB cycleLab false true := by
  constructor
  · exact ⟨11,by decide +kernel,12,by decide +kernel,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨13,by decide +kernel,14,by decide +kernel,Or.inl rfl,by decide +kernel,by decide +kernel⟩

/-- Both blocks must be flipped together, even though each is
    individually a neutral arithmetic change for an artificial
    common weight. This fixture isolates gap geometry. -/
theorem cycle_geometry_requires_joint (C : Finset Bool)
    (h:gapSafe (mixedMask cycleMaskA cycleMaskB
      (mixedBlockSites cycleMaskA cycleMaskB cycleLab C)) 10 15) :
    true∈C↔false∈C := by
  have hc := (mixed_block_gap_iff cycleMaskA cycleMaskB 10 15 cycleLab C
    cycle_masks_valid.1 cycle_masks_valid.2 (by decide +kernel) (by decide +kernel)).mp h
  exact ⟨fun ht=>hc true false ht cycle_two_edges.1,
    fun hf=>hc false true hf cycle_two_edges.2⟩

#print axioms cycle_masks_valid
#print axioms cycle_two_edges
#print axioms cycle_geometry_requires_joint
end Erdos287
