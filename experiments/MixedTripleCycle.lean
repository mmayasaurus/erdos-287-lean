import NeutralTripleOrder
open scoped BigOperators
namespace Erdos287
def mixedTripleA:Finset ℕ:=Finset.Icc 8 37\{10,12,36}
def mixedTripleB:Finset ℕ:=Finset.Icc 8 37\{9,14,35}
def mixedTripleLabel (n:ℕ):Bool:=n=10 || n=14 || n=35

theorem mixed_triple_masks_valid:gapSafe mixedTripleA 8 37∧gapSafe mixedTripleB 8 37:=by
  constructor <;> refine ⟨by decide +kernel,by decide +kernel,?_⟩ <;>
  intro n hn hm <;> interval_cases n <;> decide +kernel

theorem mixed_triple_exact_masses:gridMass mixedTripleA=gridMass mixedTripleB:=by decide +kernel

theorem mixed_triple_each_neutral:
    ∀ i:Bool,signedDelta mixedTripleA mixedTripleB (fun n=>(1:ℚ)/n)
      (mixedBlockSites mixedTripleA mixedTripleB mixedTripleLabel {i})=0:=by decide +kernel

theorem mixed_triple_two_edges:
    blockEdge mixedTripleA mixedTripleB mixedTripleLabel false true∧
    blockEdge mixedTripleA mixedTripleB mixedTripleLabel true false:=by
  exact ⟨⟨9,by decide +kernel,10,by decide +kernel,Or.inl rfl,by decide +kernel,by decide +kernel⟩,
    ⟨35,by decide +kernel,36,by decide +kernel,Or.inl rfl,by decide +kernel,by decide +kernel⟩⟩

/-- Real equal-mass harmonic exchange cycle: neither individual
neutral block can be performed first, despite both endpoint
masks being gap-valid. Both must flip together. -/
theorem mixed_triple_requires_joint (C:Finset Bool)
    (h:gapSafe (mixedMask mixedTripleA mixedTripleB
      (mixedBlockSites mixedTripleA mixedTripleB mixedTripleLabel C)) 8 37):
    true∈C↔false∈C:=by
  have hc:=(mixed_block_gap_iff mixedTripleA mixedTripleB 8 37 mixedTripleLabel C
    mixed_triple_masks_valid.1 mixed_triple_masks_valid.2 (by decide +kernel) (by decide +kernel)).mp h
  exact ⟨fun h=>hc true false h mixed_triple_two_edges.2,fun h=>hc false true h mixed_triple_two_edges.1⟩

theorem mixed_triple_two_moves_fail:
    ¬gapSafe (mixedMask mixedTripleA mixedTripleB (mixedBlockSites mixedTripleA mixedTripleB mixedTripleLabel {true})) 8 37∧
    ¬gapSafe (mixedMask mixedTripleA mixedTripleB (mixedBlockSites mixedTripleA mixedTripleB mixedTripleLabel {false})) 8 37:=by
  constructor
  · intro h
    exact (by decide : false∉({true}:Finset Bool)) ((mixed_triple_requires_joint _ h).mp (by decide))
  · intro h
    exact (by decide : true∉({false}:Finset Bool)) ((mixed_triple_requires_joint _ h).mpr (by decide))
#print axioms mixed_triple_masks_valid
#print axioms mixed_triple_exact_masses
#print axioms mixed_triple_each_neutral
#print axioms mixed_triple_requires_joint
#print axioms mixed_triple_two_moves_fail
end Erdos287
