import TargetGridPoleRepairBracket
import TargetGridExact
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem tg_repair_baseline_sum : tgRepairMass=(∑ d∈tgRepairA,(1:ℚ)/d)-(∑ z∈tgPairs.toFinset,∑ d∈tgU z,(1:ℚ)/d) := by
  change (∑ d∈tgRepairA\(tgPairs.toFinset.biUnion tgU),(1:ℚ)/d)=_
  apply packet_base_mass tgRepairA tgPairs.toFinset tgU tgV
  · intro z hz d hd
    have h : ∀ z∈tgPairs.toFinset,tgU z⊆tgP := by decide +kernel
    exact (Finset.mem_filter.mp (tg_repair_protected d (h z hz hd))).2.2.2.1
  · exact tg_disjoint
theorem tg_repair_exact (t:ℕ) (ht:t ≤ 4524) :
    ∃ S⊆tgRepairA,compactGapSafe S 150 730∧
      (∀ d∈S,¬367∣d)∧
      (Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ d∈S,Nat.lcmUpto 730/d)∧
      (∑ d∈S,(1:ℚ)/d)=tgRepairMass-t*(1/21621600:ℚ) := by
  have hP : tgP⊆Finset.Icc 150 730 := by decide +kernel
  have hpar : ∀ d∈tgP,d%2=0 := by decide +kernel
  have hE : ∀ z∈tgPairs.toFinset,tgU z∪tgV z⊆safeEvenReserve tgP tgRepairA 150 730 := by
    have h : ∀ z∈tgPairs.toFinset,tgU z∪tgV z⊆tgP := by decide +kernel
    intro z hz d hd
    exact tg_repair_protected d (h z hz hd)
  have hspan : t ≤ digitSpan (tgPairs.map (fun z=>(tgWeight z,1))) := by rw [tg_span]; exact ht
  obtain ⟨S,hS,hg,hh,he⟩:=protected_packet_radix tgRepairA tgP tgPairs tgWeight tgU tgV (1/21621600) 730 650 150
    (by decide) (by decide) Finset.sdiff_subset tg_repair_geometry hP hpar tg_power tg_repair_high hE tg_disjoint
    (by decide +kernel) tg_complete tg_weights t hspan
  refine ⟨S,hS,hg,fun d hd=>tg_repair_omits_pole d (hS hd),hh,?_⟩
  rw [tg_repair_baseline_sum]
  exact he
#print axioms tg_repair_exact
end Erdos287
