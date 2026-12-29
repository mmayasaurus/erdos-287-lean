import ProtectedPacketRadix
import AllPoleGridGeometry
import AllPoleGridHigh
import AllPoleGridMenus
import TargetGridTransfer
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ap_baseline_sum : apMass=(∑ d∈apA,(1:ℚ)/d)-(∑ z∈apPairs.toFinset,∑ d∈apU z,(1:ℚ)/d) := by
  change (∑ d∈apA\(apPairs.toFinset.biUnion apU),(1:ℚ)/d)=_
  apply packet_base_mass apA apPairs.toFinset apU apV
  · intro z hz d hd
    have h : ∀ z∈apPairs.toFinset,apU z⊆apP := by decide +kernel
    exact (Finset.mem_filter.mp (ap_protected d (h z hz hd))).2.2.2.1
  · exact ap_disjoint

theorem ap_exact (t:ℕ) (ht:t ≤ 182) :
    ∃ S⊆apA,compactGapSafe S 150 730∧
      (Nat.lcmUpto 730/Nat.lcmUpto 365∣∑ d∈S,Nat.lcmUpto 730/d)∧
      (∑ d∈S,(1:ℚ)/d)=apMass-t*(1/43680:ℚ) := by
  have hP : apP⊆Finset.Icc 150 730 := by decide +kernel
  have hpar : ∀ d∈apP,d%2=0 := by decide +kernel
  have hE : ∀ z∈apPairs.toFinset,apU z∪apV z⊆safeEvenReserve apP apA 150 730 := by
    have h : ∀ z∈apPairs.toFinset,apU z∪apV z⊆apP := by decide +kernel
    intro z hz d hd
    exact ap_protected d (h z hz hd)
  rw [ap_baseline_sum]
  apply protected_packet_radix apA apP apPairs apWeight apU apV (1/43680) 730 365 150
    (by decide) (by decide) ap_sub ap_geometry hP hpar ap_power ap_high hE ap_disjoint
    (by decide +kernel) ap_complete ap_weights t
  rw [ap_span]
  exact ht

#print axioms ap_exact
end Erdos287
