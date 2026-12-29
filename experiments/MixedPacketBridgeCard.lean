import MixedPacketBridgeFixture
import ProtectedPacketRadixCard
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mb_exact_card (t:ℕ) (ht:t ≤ 63350) :
    ∃ S⊆mrA,compactGapSafe S 100 730∧
      (Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ d∈S,Nat.lcmUpto 730/d)∧
      S.card=585∧
      (∑ d∈S,(1:ℚ)/d)=(∑ d∈mrA,(1:ℚ)/d)-(∑ z∈mbPairs.toFinset,∑ d∈mbU z,(1:ℚ)/d)-t*(1/21621600:ℚ) := by
  obtain ⟨S,hSA,hsg,hsp,hc,hm⟩:=protected_packet_radix_card mrA mbP mbPairs mbWeight mbU mbV (1/21621600) 730 650 100
    (by decide) (by decide) (by decide +kernel) mr_geometry (by decide +kernel)
    (by decide +kernel) mb_power mr_high (by decide +kernel) mb_disjoint
    (by decide +kernel) mb_complete mb_weights mb_same_count t (by rw [mb_span];exact ht)
  have h1 : mrA.card=619 := by decide +kernel
  have h2 : (∑ z∈mbPairs.toFinset,(mbU z).card)=34 := by decide +kernel
  rw [h1,h2] at hc
  exact ⟨S,hSA,hsg,hsp,by omega,hm⟩

#print axioms mb_exact_card
end Erdos287
