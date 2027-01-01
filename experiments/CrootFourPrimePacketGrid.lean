import CrootFourPrimeAlternatives
import CrootCrossRowPacketGrid
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def crossFourPacket (b c d:Bool) (F:Finset (ℕ×ℕ)):Finset ℕ :=
  crossFourS b c d\crossPacketSites F

theorem cross_four_packet_result (b c d:Bool) (F:Finset (ℕ×ℕ)) (hF:F⊆ppPairs.toFinset)
    (t:ℕ) (ht:∑ z∈F,ppWeight z=t):
    gapSafe (crossFourPacket b c d F) 100 730 ∧
    (Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ n∈crossFourPacket b c d F,Nat.lcmUpto 730/n)∧
    (∀ p∈({29,31,37,53}:Finset ℕ),p∣∑ n∈crossFourPacket b c d F,Nat.lcmUpto 730/n)∧
    (crossFourPacket b c d F).card+22+(crossFourD b c d).card=619 ∧
    crootMass (crossFourPacket b c d F)=crootMass mrA-
      (997/52080+7/740+39/2120)-(∑ z∈ppPairs.toFinset,crootMass (ppU z))-(t:ℚ)*(1/14414400):=by
  let A:=crossFourS b c d
  let T:=crossPacketSites F
  have hT:T⊆ppP:=cross_packet_sites_subset F
  have hP0:∀ b c d:Bool,ppP⊆safeEvenReserve ppP (crossFourS b c d) 100 730:=by decide +kernel
  have hP:=hP0 b c d
  have hTA:T⊆A:=fun n hn=>(Finset.mem_filter.mp (hP (hT hn))).2.2.2.1
  have hab:A⊆Finset.Icc 100 730:=Finset.sdiff_subset.trans (by decide +kernel : mrA⊆Finset.Icc 100 730)
  have hh:=cross_four_digits b c d
  have hgeom:=safe_even_reserve_delete ppP A T 730 650 100 (by decide) (by decide)
    hab (cross_four_geometry b c d) (by decide +kernel) (by decide +kernel) pp_power hh.2.2.2.2 (hT.trans hP)
  have hpd:∀ p∈({29,31,37,53}:Finset ℕ),∀ n∈ppP,p∣Nat.lcmUpto 730/n:=by decide +kernel
  have hpA:∀ p∈({29,31,37,53}:Finset ℕ),p∣∑ n∈A,Nat.lcmUpto 730/n:=by
    intro p hp
    have he:p=29∨p=31∨p=37∨p=53:=by simpa using hp
    rcases he with rfl|rfl|rfl|rfl
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2.1
  have hpF:∀ p∈({29,31,37,53}:Finset ℕ),p∣∑ n∈A\T,Nat.lcmUpto 730/n:=by
    intro p hp
    have hpd':p∣∑ n∈T,Nat.lcmUpto 730/n:=Finset.dvd_sum (fun n hn=>hpd p hp n (hT hn))
    have he:=Finset.sum_sdiff (f:=fun n=>Nat.lcmUpto 730/n) hTA
    exact (Nat.dvd_add_iff_left hpd').2 (he.symm ▸ hpA p hp)
  have hsub0:∀ b c d:Bool,crossFourD b c d⊆mrA:=by decide +kernel
  have hsub:=hsub0 b c d
  have hcA:=Finset.card_sdiff_add_card_eq_card hsub
  have hcT:=Finset.card_sdiff_add_card_eq_card hTA
  have hbase:mrA.card=619:=by decide +kernel
  have hTc:T.card=22:=cross_packet_card F
  have hc:(A\T).card+22+(crossFourD b c d).card=619:=by
    change A.card+(crossFourD b c d).card=mrA.card at hcA
    rw [←hTc,hcT,hcA,hbase]
  have hAm:crootMass A=crootMass mrA-crootMass (crossFourD b c d):=
    croot_protected_union_mass mrA _ hsub
  have hmass:crootMass (A\T)=crootMass A-crootMass T:=croot_protected_union_mass A T hTA
  refine ⟨hgeom.2.1,hgeom.2.2,hpF,hc,?_⟩
  change crootMass (A\T)=_
  rw [hmass,hAm,cross_four_mass,cross_packet_mass F hF t ht]
  ring

theorem cross_four_packet_distinct (F:Finset (ℕ×ℕ)) (b c d b' c' d':Bool)
    (h:crossFourPacket b c d F=crossFourPacket b' c' d' F):
    b=b'∧c=c'∧d=d':=by
  have hT:crossPacketSites F⊆ppP:=cross_packet_sites_subset F
  have hD (b c d:Bool):crossFourD b c d⊆mrA:=by cases b <;> cases c <;> cases d <;> decide +kernel
  apply cross_four_distinct b c d b' c' d'
  ext n
  constructor
  · intro hn
    have hnP:n∉ppP:=fun hnP=>Finset.disjoint_left.mp (cross_four_reserve b c d) hn hnP
    by_contra hno
    have hx:n∈crossFourPacket b' c' d' F:=Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hD b c d hn,hno⟩,fun ht=>hnP (hT ht)⟩
    rw [←h] at hx
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 hn
  · intro hn
    have hnP:n∉ppP:=fun hnP=>Finset.disjoint_left.mp (cross_four_reserve b' c' d') hn hnP
    by_contra hno
    have hx:n∈crossFourPacket b c d F:=Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hD b' c' d' hn,hno⟩,fun ht=>hnP (hT ht)⟩
    rw [h] at hx
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 hn

theorem cross_four_packet_grid (t:ℕ) (ht:t≤86):
    ∃ F⊆ppPairs.toFinset,∑ z∈F,ppWeight z=t ∧
    (∀ b c d b' c' d':Bool,crossFourPacket b c d F=crossFourPacket b' c' d' F→b=b'∧c=c'∧d=d')∧
    ∀ b c d:Bool,gapSafe (crossFourPacket b c d F) 100 730 ∧
      (Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ n∈crossFourPacket b c d F,Nat.lcmUpto 730/n)∧
      (∀ p∈({29,31,37,53}:Finset ℕ),p∣∑ n∈crossFourPacket b c d F,Nat.lcmUpto 730/n)∧
      (crossFourPacket b c d F).card+22+(crossFourD b c d).card=619 ∧
      crootMass (crossFourPacket b c d F)=crootMass mrA-
      (997/52080+7/740+39/2120)-(∑ z∈ppPairs.toFinset,crootMass (ppU z))-(t:ℚ)*(1/14414400):=by
  have ht':t≤digitSpan (ppPairs.map fun z=>(ppWeight z,1)):=by rwa [pp_span]
  obtain ⟨F,hF,hs⟩:=digit_pair_subset ppPairs ppWeight (by decide) pp_complete t ht'
  exact ⟨F,hF,hs,cross_four_packet_distinct F,fun b c d=>cross_four_packet_result b c d F hF t hs⟩
#print axioms cross_four_packet_result
#print axioms cross_four_packet_distinct
#print axioms cross_four_packet_grid
end
end Erdos287
