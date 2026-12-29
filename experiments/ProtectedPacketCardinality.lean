import ProtectedPacketChoice
open scoped BigOperators
namespace Erdos287

/-- Equal-size alternatives preserve the total number of selected
denominators even for composite packets. -/
theorem protected_packet_choices_card {I:Type*} [DecidableEq I]
    (A P:Finset ℕ) (E F:Finset I) (U V:I→Finset ℕ)
    (M B a:ℕ) (hB:B ≤ M) (ha:0 < a)
    (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M) (hpar:∀ d∈P,d%2=0)
    (hsmooth:∀ d∈P,boundedPrimePowers d B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hE:∀ z∈E,U z∪V z⊆safeEvenReserve P A a M)
    (hdis:(↑E:Set I).PairwiseDisjoint (fun z=>U z∪V z))
    (hF:F⊆E) (hcard:∀ z∈E,(U z).card=(V z).card):
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
      S.card+(∑ z∈E,(U z).card)=A.card∧
      ∀ (G:Type) [AddCommGroup G] (w:ℕ→G),
        (∑ d∈S,w d)=(∑ d∈A,w d)-(∑ z∈E,∑ d∈U z,w d)-
          ∑ z∈F,((∑ d∈V z,w d)-(∑ d∈U z,w d)) := by
  obtain ⟨S,hSA,hsg,hsp,he⟩:=protected_packet_choices A P E F U V M B a
    hB ha hA hg hP hpar hsmooth hpass hE hdis hF
  have hc:=he ℤ (fun _=>1)
  simp at hc
  have hzero : (∑ z∈F,(((V z).card:ℤ)-(U z).card))=0 := by
    apply Finset.sum_eq_zero
    intro z hz
    rw [hcard z (hF hz),sub_self]
  rw [Finset.sum_sub_distrib] at hzero
  rw [hzero] at hc
  have hc' : (S.card:ℤ)+(∑ z∈E,((U z).card:ℤ))=A.card := by omega
  exact ⟨S,hSA,hsg,hsp,by exact_mod_cast hc',he⟩

#print axioms protected_packet_choices_card
end Erdos287
