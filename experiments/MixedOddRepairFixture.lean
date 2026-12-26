import MixedParityRepairFixture
import RestrictedBackboneTargets
open scoped BigOperators
namespace Erdos287

def repaired20100 : Finset ℕ := repairedParityMask 20 100 {22,64} ∪ {33,55,77,95}

/-- Two distinct actual odd-prime rows clear while preserving the full
dyadic clearance, every earlier selected site, and gap safety. -/
theorem mixed_odd_repair_20_100 :
    repaired20100⊆Finset.Icc 20 100 ∧
    repairedParityMask 20 100 {22,64}⊆repaired20100 ∧
    gapSafe repaired20100 20 100 ∧
    (2^Nat.log 2 100*11*19)∣(∑ n∈repaired20100,Nat.lcmUpto 100/n) ∧
    repaired20100.card=47 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  obtain hg:=mixed_parity_20_100.1
  refine ⟨Finset.mem_union_left _ hg.1,Finset.mem_union_left _ hg.2.1,?_⟩
  intro i hi hm
  rcases hg.2.2 i hi hm with h|h
  · exact Or.inl (Finset.mem_union_left _ h)
  · exact Or.inr (Finset.mem_union_left _ h)
#print axioms mixed_odd_repair_20_100
end Erdos287
