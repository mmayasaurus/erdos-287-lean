import ProtectedPacketRadix
import MultiPoleRepairGeometry
import MultiPoleRepairData
import LargePoleGridMenus
import TargetGridTransfer
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mr_baseline_sum : mrMass=(∑ d∈mrA,(1:ℚ)/d)-(∑ z∈lpPairs.toFinset,∑ d∈lpU z,(1:ℚ)/d) := by
  change (∑ d∈mrA\(lpPairs.toFinset.biUnion lpU),(1:ℚ)/d)=_
  apply packet_base_mass mrA lpPairs.toFinset lpU lpV
  · intro z hz d hd
    have h : ∀ z∈lpPairs.toFinset,lpU z⊆lpP := by decide +kernel
    exact (Finset.mem_filter.mp (mr_protected d (h z hz hd))).2.2.2.1
  · exact lp_disjoint

theorem mr_exact (t:ℕ) (ht:t ≤ 21077) :
    ∃ S⊆mrA,compactGapSafe S 350 1600∧
      (Nat.lcmUpto 1600/Nat.lcmUpto 800∣∑ d∈S,Nat.lcmUpto 1600/d)∧
      (∑ d∈S,(1:ℚ)/d)=mrMass-t*(1/3326400:ℚ) := by
  have hP : lpP⊆Finset.Icc 350 1600 := by decide +kernel
  have hpar : ∀ d∈lpP,d%2=0 := by decide +kernel
  have hE : ∀ z∈lpPairs.toFinset,lpU z∪lpV z⊆safeEvenReserve lpP mrA 350 1600 := by
    have h : ∀ z∈lpPairs.toFinset,lpU z∪lpV z⊆lpP := by decide +kernel
    intro z hz d hd
    exact mr_protected d (h z hz hd)
  rw [mr_baseline_sum]
  apply protected_packet_radix mrA lpP lpPairs lpWeight lpU lpV (1/3326400) 1600 800 350
    (by decide) (by decide) mr_sub mr_geometry hP hpar lp_power mr_high hE lp_disjoint
    (by decide +kernel) lp_complete lp_weights t
  rw [lp_span]
  exact ht

#print axioms mr_exact
end Erdos287
