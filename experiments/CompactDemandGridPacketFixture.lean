import CompactDemandGridCountBits
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def countPacketSites : List (Finset ℕ × Finset ℕ) :=
  [({42,90},{65,91,117}),({36,84},{45,105,126}),({44},{66,132}),
   ({48,56},{63,72,112}),({40,60},{39,120,130}),({33,88},{52,78,104}),
   ({35,77},{55,70,110})]

def countPacketChoices : List (Finset ℕ × Finset ℕ) → Finset (Finset ℕ)
  | [] => {∅}
  | (A,B)::xs => (countPacketChoices xs).image (A ∪ ·) ∪
    (countPacketChoices xs).image (B ∪ ·)

theorem count_packet_choices :
    (countPacketChoices countPacketSites).card=128 := by decide +kernel

theorem count_packet_mass :
    ∀ U∈countPacketChoices countPacketSites,gridNumerator 720720 U=188045 := by decide +kernel

theorem count_packet_card_range :
    ((countPacketChoices countPacketSites).image Finset.card)=Finset.Icc 13 20 := by decide +kernel

#print axioms count_packet_choices
#print axioms count_packet_mass
#print axioms count_packet_card_range
end Erdos287
