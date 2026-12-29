import ProtectedPacketRadix
import LargePoleGridGeometry
import LargePoleGridHighFast
import LargePoleGridMenus
import TargetGridTransfer
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem lp_baseline_sum : lpMass=(∑ d∈lpA,(1:ℚ)/d)-(∑ z∈lpPairs.toFinset,∑ d∈lpU z,(1:ℚ)/d) := by
  change (∑ d∈lpA\(lpPairs.toFinset.biUnion lpU),(1:ℚ)/d)=_
  apply packet_base_mass lpA lpPairs.toFinset lpU lpV
  · intro z hz d hd
    have h : ∀ z∈lpPairs.toFinset,lpU z⊆lpP := by decide +kernel
    exact (Finset.mem_filter.mp (lp_protected d (h z hz hd))).2.2.2.1
  · exact lp_disjoint

theorem lp_exact (t:ℕ) (ht:t ≤ 21077) :
    ∃ S⊆lpA,compactGapSafe S 350 1600∧
      (Nat.lcmUpto 1600/Nat.lcmUpto 800∣∑ d∈S,Nat.lcmUpto 1600/d)∧
      (∑ d∈S,(1:ℚ)/d)=lpMass-t*(1/3326400:ℚ) := by
  have hP : lpP⊆Finset.Icc 350 1600 := by decide +kernel
  have hpar : ∀ d∈lpP,d%2=0 := by decide +kernel
  have hE : ∀ z∈lpPairs.toFinset,lpU z∪lpV z⊆safeEvenReserve lpP lpA 350 1600 := by
    have h : ∀ z∈lpPairs.toFinset,lpU z∪lpV z⊆lpP := by decide +kernel
    intro z hz d hd
    exact lp_protected d (h z hz hd)
  rw [lp_baseline_sum]
  apply protected_packet_radix lpA lpP lpPairs lpWeight lpU lpV (1/3326400) 1600 800 350
    (by decide) (by decide) lp_sub lp_geometry hP hpar lp_power lp_high hE lp_disjoint
    (by decide +kernel) lp_complete lp_weights t
  rw [lp_span]
  exact ht

#print axioms lp_exact
end Erdos287
