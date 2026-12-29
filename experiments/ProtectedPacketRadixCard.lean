import ProtectedPacketCardinality
import MixedRadixProtectedPairs
open scoped BigOperators
namespace Erdos287

/-- Every exact correction in a complete mixed-packet grid can be
realized at the same fixed cardinality if the alternative
packets have equal cardinality. The mass target is not relaxed. -/
theorem protected_packet_radix_card (A P:Finset ℕ) (zs:List (ℕ×ℕ)) (w:ℕ×ℕ→ℕ)
    (U V:ℕ×ℕ→Finset ℕ) (g:ℚ)
    (M B a:ℕ) (hB:B ≤ M) (ha:0 < a)
    (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M) (hpar:∀ d∈P,d%2=0)
    (hsmooth:∀ d∈P,boundedPrimePowers d B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hE:∀ z∈zs.toFinset,U z∪V z⊆safeEvenReserve P A a M)
    (hdis:(↑zs.toFinset:Set (ℕ×ℕ)).PairwiseDisjoint (fun z=>U z∪V z))
    (hn:zs.Nodup) (hc:digitComplete (zs.map fun z=>(w z,1)))
    (hw:∀ z∈zs.toFinset,(∑ d∈V z,(1:ℚ)/d)-(∑ d∈U z,(1:ℚ)/d)=(w z:ℚ)*g)
    (hcard:∀ z∈zs.toFinset,(U z).card=(V z).card)
    (t:ℕ) (ht:t ≤ digitSpan (zs.map fun z=>(w z,1))) :
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
      S.card+(∑ z∈zs.toFinset,(U z).card)=A.card∧
      (∑ d∈S,(1:ℚ)/d)=(∑ d∈A,(1:ℚ)/d)-(∑ z∈zs.toFinset,∑ d∈U z,(1:ℚ)/d)-t*g := by
  obtain ⟨F,hF,hs⟩:=digit_pair_subset zs w hn hc t ht
  obtain ⟨S,hSA,hsg,hsp,hcS,he⟩:=protected_packet_choices_card A P zs.toFinset F U V M B a
    hB ha hA hg hP hpar hsmooth hpass hE hdis hF hcard
  have hsum : (∑ z∈F,((∑ d∈V z,(1:ℚ)/d)-(∑ d∈U z,(1:ℚ)/d)))=t*g := by
    rw [Finset.sum_congr rfl (fun z hz=>hw z (hF hz)),←Finset.sum_mul]
    exact congrArg (fun k:ℚ=>k*g) (by exact_mod_cast hs)
  refine ⟨S,hSA,hsg,hsp,hcS,?_⟩
  rw [he ℚ (fun d=>(1:ℚ)/d),hsum]

#print axioms protected_packet_radix_card
end Erdos287
