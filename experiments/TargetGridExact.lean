import ProtectedPacketRadix
import TargetGridGeometry
import TargetGridHigh
import TargetGridMenus
import TargetGridTransfer
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem tg_baseline_sum : tgMass=(∑ d∈tgA,(1:ℚ)/d)-(∑ z∈tgPairs.toFinset,∑ d∈tgU z,(1:ℚ)/d) := by
  change (∑ d∈tgA\(tgPairs.toFinset.biUnion tgU),(1:ℚ)/d)=_
  apply packet_base_mass tgA tgPairs.toFinset tgU tgV
  · intro z hz d hd
    have h : ∀ z∈tgPairs.toFinset,tgU z⊆tgP := by decide +kernel
    exact (Finset.mem_filter.mp (tg_protected d (h z hz hd))).2.2.2.1
  · exact tg_disjoint

theorem tg_exact (t:ℕ) (ht:t ≤ 4524) :
    ∃ S⊆tgA,compactGapSafe S 150 730∧
      (Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ d∈S,Nat.lcmUpto 730/d)∧
      (∑ d∈S,(1:ℚ)/d)=tgMass-t*(1/21621600:ℚ) := by
  have hP : tgP⊆Finset.Icc 150 730 := by decide +kernel
  have hpar : ∀ d∈tgP,d%2=0 := by decide +kernel
  have hE : ∀ z∈tgPairs.toFinset,tgU z∪tgV z⊆safeEvenReserve tgP tgA 150 730 := by
    have h : ∀ z∈tgPairs.toFinset,tgU z∪tgV z⊆tgP := by decide +kernel
    intro z hz d hd
    exact tg_protected d (h z hz hd)
  rw [tg_baseline_sum]
  apply protected_packet_radix tgA tgP tgPairs tgWeight tgU tgV (1/21621600) 730 650 150
    (by decide) (by decide) tg_sub tg_geometry hP hpar tg_power tg_high hE tg_disjoint
    (by decide +kernel) tg_complete tg_weights t
  rw [tg_span]
  exact ht

#print axioms tg_exact
end Erdos287
