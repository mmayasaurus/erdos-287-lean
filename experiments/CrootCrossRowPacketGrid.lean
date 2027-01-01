import CrootCrossRowCompensation
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def crossPacketChoice (F:Finset (ℕ×ℕ)) (z:ℕ×ℕ):Finset ℕ :=
  if z∈F then ppV z else ppU z
def crossPacketSites (F:Finset (ℕ×ℕ)):Finset ℕ :=
  ppPairs.toFinset.biUnion (crossPacketChoice F)
def crossPacketResult (D:Finset ℕ) (F:Finset (ℕ×ℕ)):Finset ℕ :=
  crossRowTrim D\crossPacketSites F

theorem cross_packet_sites_subset (F:Finset (ℕ×ℕ)):
    crossPacketSites F⊆ppP:=by
  intro n hn
  obtain ⟨z,hz,hn⟩:=Finset.mem_biUnion.mp hn
  have h:∀ z∈ppPairs.toFinset,ppU z∪ppV z⊆ppP:=by decide +kernel
  apply h z hz
  unfold crossPacketChoice at hn
  split at hn
  · exact Finset.mem_union_right _ hn
  · exact Finset.mem_union_left _ hn

theorem cross_packet_choice_disjoint (F:Finset (ℕ×ℕ)):
    (↑ppPairs.toFinset:Set (ℕ×ℕ)).PairwiseDisjoint (crossPacketChoice F):=by
  intro z hz w hw hne
  have hf (x:ℕ×ℕ):crossPacketChoice F x⊆ppU x∪ppV x:=by
    unfold crossPacketChoice
    split
    · exact Finset.subset_union_right
    · exact Finset.subset_union_left
  exact (pp_disjoint hz hw hne).mono (hf z) (hf w)

theorem cross_packet_card (F:Finset (ℕ×ℕ)):(crossPacketSites F).card=22:=by
  unfold crossPacketSites
  rw [Finset.card_biUnion (fun z hz w hw hne=>cross_packet_choice_disjoint F hz hw hne)]
  have h:∀ z∈ppPairs.toFinset,(ppU z).card=2 ∧ (ppV z).card=2:=by decide +kernel
  rw [Finset.sum_congr rfl (fun z hz=>show (crossPacketChoice F z).card=2 by
    unfold crossPacketChoice
    split
    · exact (h z hz).2
    · exact (h z hz).1)]
  decide +kernel

theorem cross_packet_mass (F:Finset (ℕ×ℕ)) (hF:F⊆ppPairs.toFinset)
    (t:ℕ) (ht:∑ z∈F,ppWeight z=t):
    crootMass (crossPacketSites F)=
      (∑ z∈ppPairs.toFinset,crootMass (ppU z))+(t:ℚ)*(1/14414400):=by
  unfold crootMass crossPacketSites
  rw [Finset.sum_biUnion (fun z hz w hw hne=>cross_packet_choice_disjoint F hz hw hne)]
  have he:∀ z∈ppPairs.toFinset,
    (∑ d∈crossPacketChoice F z,(1:ℚ)/d)=
    (∑ d∈ppU z,(1:ℚ)/d)+(if z∈F then (ppWeight z:ℚ)*(1/14414400) else 0):=by
    intro z hz
    unfold crossPacketChoice
    split_ifs
    · have h:=pp_weights z hz
      linarith
    · ring
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hF,←Finset.sum_mul]
  have hcast:(∑ z∈F,(ppWeight z:ℚ))=t:=by exact_mod_cast ht
  rw [hcast]

theorem cross_packet_result (D:Finset ℕ) (hD:D=crossRowA∨D=crossRowB)
    (F:Finset (ℕ×ℕ)) (hF:F⊆ppPairs.toFinset) (t:ℕ)
    (ht:∑ z∈F,ppWeight z=t):
    crossPacketResult D F⊆mrA ∧
    gapSafe (crossPacketResult D F) 100 730 ∧
    (Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ d∈crossPacketResult D F,Nat.lcmUpto 730/d)∧
    (29∣∑ d∈crossPacketResult D F,Nat.lcmUpto 730/d)∧
    (31∣∑ d∈crossPacketResult D F,Nat.lcmUpto 730/d)∧
    (crossPacketResult D F).card=591 ∧
    crootMass (crossPacketResult D F)=crootMass mrA-997/52080-
      (∑ z∈ppPairs.toFinset,crootMass (ppU z))-(t:ℚ)*(1/14414400):=by
  let A:=crossRowTrim D
  let T:=crossPacketSites F
  have hT:T⊆ppP:=cross_packet_sites_subset F
  have hP:ppP⊆safeEvenReserve ppP A 100 730:=by
    rcases hD with rfl|rfl <;> decide +kernel
  have hTA:T⊆A:=fun d hd=>(Finset.mem_filter.mp (hP (hT hd))).2.2.2.1
  have hAsub:A⊆mrA:=Finset.sdiff_subset
  have hAb:A⊆Finset.Icc 100 730:=hAsub.trans (by decide +kernel)
  have hAg:compactGapSafe A 100 730:=(cross_row_trim_geometry D hD).1
  have hAh:Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ d∈A,Nat.lcmUpto 730/d:=by
    rcases hD with rfl|rfl
    · exact cross_row_trim_high.1
    · exact cross_row_trim_high.2
  have hs:=safe_even_reserve_delete ppP A T 730 650 100 (by decide) (by decide)
    hAb hAg (by decide +kernel) (by decide +kernel) pp_power hAh (hT.trans hP)
  have hA29:29∣∑ d∈A,Nat.lcmUpto 730/d:=by
    rcases hD with rfl|rfl
    · exact cross_row_trim_digits.1
    · exact cross_row_trim_digits.2.2.1
  have hA31:31∣∑ d∈A,Nat.lcmUpto 730/d:=by
    rcases hD with rfl|rfl
    · exact cross_row_trim_digits.2.1
    · exact cross_row_trim_digits.2.2.2
  have hpd:∀ d∈ppP,29∣Nat.lcmUpto 730/d ∧ 31∣Nat.lcmUpto 730/d:=by decide +kernel
  have h29:29∣∑ d∈T,Nat.lcmUpto 730/d:=Finset.dvd_sum (fun d hd=>(hpd d (hT hd)).1)
  have h31:31∣∑ d∈T,Nat.lcmUpto 730/d:=Finset.dvd_sum (fun d hd=>(hpd d (hT hd)).2)
  have hsplit:=Finset.sum_sdiff (f:=fun d=>Nat.lcmUpto 730/d) hTA
  have hfin29:29∣∑ d∈A\T,Nat.lcmUpto 730/d:= (Nat.dvd_add_iff_left h29).2 (hsplit.symm ▸ hA29)
  have hfin31:31∣∑ d∈A\T,Nat.lcmUpto 730/d:= (Nat.dvd_add_iff_left h31).2 (hsplit.symm ▸ hA31)
  have hac:A.card=613:=by rcases hD with rfl|rfl <;> decide +kernel
  have hc:=Finset.card_sdiff_add_card_eq_card hTA
  have hTc:T.card=22:=cross_packet_card F
  have hm:crootMass (A\T)=crootMass A-crootMass T:=croot_protected_union_mass A T hTA
  have hAm:crootMass A=crootMass mrA-997/52080:=(cross_row_trim_geometry D hD).2
  have hcard:(A\T).card=591:=by
    rw [hac,hTc] at hc
    exact Nat.add_right_cancel (show (A\T).card+22=591+22 from hc)
  change A\T⊆mrA ∧ _
  refine ⟨Finset.sdiff_subset.trans hAsub,hs.2.1,hs.2.2,hfin29,hfin31,hcard,?_⟩
  change crootMass (A\T)=_
  rw [hm,hAm,cross_packet_mass F hF t ht]
  ring

/-- Both alternatives coexist at each of the 87 masses, with exactly
591 terms, both prime constraints and the original high digits. -/
theorem cross_row_packet_grid (t:ℕ) (ht:t≤86):
    ∃ F⊆ppPairs.toFinset,∑ z∈F,ppWeight z=t ∧
      crossPacketResult crossRowA F≠crossPacketResult crossRowB F ∧
      ∀ D, (D=crossRowA∨D=crossRowB) →
      crossPacketResult D F⊆mrA ∧ gapSafe (crossPacketResult D F) 100 730 ∧
      (Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ d∈crossPacketResult D F,Nat.lcmUpto 730/d)∧
      (29∣∑ d∈crossPacketResult D F,Nat.lcmUpto 730/d)∧
      (31∣∑ d∈crossPacketResult D F,Nat.lcmUpto 730/d)∧
      (crossPacketResult D F).card=591 ∧
      crootMass (crossPacketResult D F)=crootMass mrA-997/52080-
      (∑ z∈ppPairs.toFinset,crootMass (ppU z))-(t:ℚ)*(1/14414400):=by
  have ht':t≤digitSpan (ppPairs.map fun z=>(ppWeight z,1)):=by rwa [pp_span]
  obtain ⟨F,hF,hs⟩:=digit_pair_subset ppPairs ppWeight (by decide) pp_complete t ht'
  refine ⟨F,hF,hs,?_,fun D hD=>cross_packet_result D hD F hF t hs⟩
  intro he
  have hb:248∈crossPacketResult crossRowB F:=by
    unfold crossPacketResult crossRowTrim
    apply Finset.mem_sdiff.mpr
    exact ⟨by decide +kernel,fun h=>(by decide :248∉ppP) (cross_packet_sites_subset F h)⟩
  have ha:248∉crossPacketResult crossRowA F:=by
    intro hn
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hn).1).2 (by decide)
  exact ha (he.symm ▸ hb)
#print axioms cross_packet_sites_subset
#print axioms cross_packet_card
#print axioms cross_packet_mass
#print axioms cross_packet_result
#print axioms cross_row_packet_grid
end
end Erdos287
