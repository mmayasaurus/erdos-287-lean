import ProtectedPacketRadix
import RebuiltGridGeometry
import RebuiltGridHigh
import RebuiltGridMenus
import TargetGridTransfer
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rb_baseline_sum : rbMass=(∑ d∈rbA,(1:ℚ)/d)-(∑ z∈rbPairs.toFinset,∑ d∈rbU z,(1:ℚ)/d) := by
  change (∑ d∈rbA\(rbPairs.toFinset.biUnion rbU),(1:ℚ)/d)=_
  apply packet_base_mass rbA rbPairs.toFinset rbU rbV
  · intro z hz d hd
    have h : ∀ z∈rbPairs.toFinset,rbU z⊆rbP := by decide +kernel
    exact (Finset.mem_filter.mp (rb_protected d (h z hz hd))).2.2.2.1
  · exact rb_disjoint

theorem rb_exact (t:ℕ) (ht:t ≤ 10377) :
    ∃ S⊆rbA,compactGapSafe S 350 1600∧
      (Nat.lcmUpto 1600/Nat.lcmUpto 800∣∑ d∈S,Nat.lcmUpto 1600/d)∧
      (∑ d∈S,(1:ℚ)/d)=rbMass-t*(1/4324320:ℚ) := by
  have hP : rbP⊆Finset.Icc 350 1600 := by decide +kernel
  have hpar : ∀ d∈rbP,d%2=0 := by decide +kernel
  have hE : ∀ z∈rbPairs.toFinset,rbU z∪rbV z⊆safeEvenReserve rbP rbA 350 1600 := by
    have h : ∀ z∈rbPairs.toFinset,rbU z∪rbV z⊆rbP := by decide +kernel
    intro z hz d hd
    exact rb_protected d (h z hz hd)
  rw [rb_baseline_sum]
  apply protected_packet_radix rbA rbP rbPairs rbWeight rbU rbV (1/4324320) 1600 800 350
    (by decide) (by decide) rb_sub rb_geometry hP hpar rb_power rb_high hE rb_disjoint
    (by decide +kernel) rb_complete rb_weights t
  rw [rb_span]
  exact ht

#print axioms rb_exact
end Erdos287
