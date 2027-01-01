import CrootEightPrimeMaskCheck
import CrootCrossRowPacketGrid
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def eightPacketResult (D:Finset ℕ) (F:Finset (ℕ×ℕ)):Finset ℕ := eightBase D\crossPacketSites F
theorem eight_packet_reserve (D:Finset ℕ) (hD:D∈eightSeedSets):
    ppP⊆safeEvenReserve ppP (eightBase D) 100 730:=by
  have hP:∀ n∈ppP,100<n∧n<730∧n∈mrA∧n-1∈mrA∧n+1∈mrA∧n%2=0:=by decide +kernel
  have hnD:∀ n∈ppP,n∉D:=fun n hn hd=>Finset.disjoint_left.mp eight_pool_disjoint (eight_seed_subset D hD hd) hn
  intro n hn
  obtain ⟨ha,hm,hA,hl,hr,hpar⟩:=hP n hn
  refine Finset.mem_filter.mpr ⟨hn,ha,hm,Finset.mem_sdiff.mpr ⟨hA,hnD n hn⟩,
    Finset.mem_sdiff.mpr ⟨hl,?_⟩,Finset.mem_sdiff.mpr ⟨hr,?_⟩⟩
  · intro h
    have hp: (n-1)%2=0:=(eight_pool_geometry _ (eight_seed_subset D hD h)).2.2.1
    omega
  · intro h
    have hp: (n+1)%2=0:=(eight_pool_geometry _ (eight_seed_subset D hD h)).2.2.1
    omega

theorem eight_packet_result (D:Finset ℕ) (hD:D∈eightSeedSets) (F:Finset (ℕ×ℕ))
    (hF:F⊆ppPairs.toFinset) (t:ℕ) (ht:∑ z∈F,ppWeight z=t):
    gapSafe (eightPacketResult D F) 100 730 ∧
    (Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ n∈eightPacketResult D F,Nat.lcmUpto 730/n)∧
    (∀ p∈eightPrimes,p∣∑ n∈eightPacketResult D F,Nat.lcmUpto 730/n)∧
    (eightPacketResult D F).card=570 ∧
    crootMass (eightPacketResult D F)=crootMass mrA-1020456316813/11559416431248-
      (∑ z∈ppPairs.toFinset,crootMass (ppU z))-(t:ℚ)*(1/14414400):=by
  let A:=eightBase D
  let T:=crossPacketSites F
  have hT:T⊆ppP:=cross_packet_sites_subset F
  have hP:=eight_packet_reserve D hD
  have hTA:T⊆A:=fun n hn=>(Finset.mem_filter.mp (hP (hT hn))).2.2.2.1
  have hab:A⊆Finset.Icc 100 730:=Finset.sdiff_subset.trans (by decide +kernel : mrA⊆Finset.Icc 100 730)
  have hgeom:=safe_even_reserve_delete ppP A T 730 650 100 (by decide) (by decide)
    hab (eight_seed_gap D hD) (by decide +kernel) (by decide +kernel) pp_power (eight_seed_high D hD) (hT.trans hP)
  have hpd:∀ p∈eightPrimes,∀ n∈ppP,p∣Nat.lcmUpto 730/n:=by decide +kernel
  have hpF:∀ p∈eightPrimes,p∣∑ n∈A\T,Nat.lcmUpto 730/n:=by
    intro p hp
    have hpd':p∣∑ n∈T,Nat.lcmUpto 730/n:=Finset.dvd_sum (fun n hn=>hpd p hp n (hT hn))
    have he:=Finset.sum_sdiff (f:=fun n=>Nat.lcmUpto 730/n) hTA
    exact (Nat.dvd_add_iff_left hpd').2 (he.symm ▸ eight_seed_digits D hD p hp)
  have hsub:=eight_seed_sub D hD
  have hcA:=Finset.card_sdiff_add_card_eq_card hsub
  have hcT:=Finset.card_sdiff_add_card_eq_card hTA
  have hbase:mrA.card=619:=by decide +kernel
  have hTc:T.card=22:=cross_packet_card F
  have hDc:D.card=27:=(eight_seed_card_mass D hD).1
  have hcA':A.card=592:=by
    change A.card+D.card=mrA.card at hcA
    rw [hDc,hbase] at hcA
    exact Nat.add_right_cancel (show A.card+27=592+27 from hcA)
  have hc:(A\T).card=570:=by
    rw [hTc,hcA'] at hcT
    exact Nat.add_right_cancel (show (A\T).card+22=570+22 from hcT)
  have hAm:crootMass A=crootMass mrA-crootMass D:=
    croot_protected_union_mass mrA _ hsub
  have hmass:crootMass (A\T)=crootMass A-crootMass T:=croot_protected_union_mass A T hTA
  refine ⟨hgeom.2.1,hgeom.2.2,hpF,hc,?_⟩
  change crootMass (A\T)=_
  rw [hmass,hAm,(eight_seed_card_mass D hD).2,cross_packet_mass F hF t ht]
  ring
theorem eight_packet_distinct (F:Finset (ℕ×ℕ)) (D E:Finset ℕ) (hD:D∈eightSeedSets) (hE:E∈eightSeedSets)
    (h:eightPacketResult D F=eightPacketResult E F):D=E:=by
  have hT:crossPacketSites F⊆ppP:=cross_packet_sites_subset F
  ext n
  constructor
  · intro hn
    have hnP:n∉ppP:=fun hnP=>Finset.disjoint_left.mp eight_pool_disjoint (eight_seed_subset D hD hn) hnP
    by_contra hno
    have hx:n∈eightPacketResult E F:=Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨eight_seed_sub D hD hn,hno⟩,fun ht=>hnP (hT ht)⟩
    rw [←h] at hx
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 hn
  · intro hn
    have hnP:n∉ppP:=fun hnP=>Finset.disjoint_left.mp eight_pool_disjoint (eight_seed_subset E hE hn) hnP
    by_contra hno
    have hx:n∈eightPacketResult D F:=Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨eight_seed_sub E hE hn,hno⟩,fun ht=>hnP (hT ht)⟩
    rw [h] at hx
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 hn

theorem eight_packet_grid (t:ℕ) (ht:t≤86):
    ∃ S:Finset (Finset ℕ),S.card=129∧∀ A∈S,
      gapSafe A 100 730 ∧
      (Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ n∈A,Nat.lcmUpto 730/n)∧
      (∀ p∈eightPrimes,p∣∑ n∈A,Nat.lcmUpto 730/n)∧
      A.card=570∧
      crootMass A=crootMass mrA-1020456316813/11559416431248-
      (∑ z∈ppPairs.toFinset,crootMass (ppU z))-(t:ℚ)*(1/14414400):=by
  have ht':t≤digitSpan (ppPairs.map fun z=>(ppWeight z,1)):=by rwa [pp_span]
  obtain ⟨F,hF,hs⟩:=digit_pair_subset ppPairs ppWeight (by decide) pp_complete t ht'
  let S:=eightSeedSets.image (fun D=>eightPacketResult D F)
  have hi:Set.InjOn (fun D=>eightPacketResult D F) eightSeedSets:=by
    intro D hD E hE h
    exact eight_packet_distinct F D E hD hE h
  refine ⟨S,?_,?_⟩
  · dsimp [S]
    rw [Finset.card_image_of_injOn hi,eight_seed_count]
  · intro A hA
    obtain ⟨D,hD,rfl⟩:=Finset.mem_image.mp hA
    exact eight_packet_result D hD F hF t hs
#print axioms eight_packet_reserve
#print axioms eight_packet_result
#print axioms eight_packet_distinct
#print axioms eight_packet_grid
end
end Erdos287
