import CompactExpandedBandSites
open scoped BigOperators
namespace Erdos287.FreeLayerLift.Expanded
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def boundedRow (p e:ℕ) : Finset ℕ := (Finset.range e).biUnion (boundedLayer p e)
noncomputable def boundedPool (e:ℕ→ℕ) : Finset ℕ := evenBasePrimes.biUnion (fun p=>boundedRow p (e p))

theorem bounded_row_geometry (B p e:ℕ) (hp:p∈evenBasePrimes)
    (hlo:90*p^(e+1)<100*B) (hhi:B<p^(e+1)) (hB:1000≤B)
    (d:ℕ) (hd:d∈boundedRow p e) :
    (B+4)/5<d ∧ d<B ∧ Even d ∧ (∀ q∈evenBasePrimes,q≠p→¬q∣d) := by
  obtain ⟨i,hi,hd'⟩:=Finset.mem_biUnion.mp hd
  exact bounded_layer_geometry B p e i hp (Finset.mem_range.mp hi) hlo hhi hB d hd'

theorem bounded_carrier (p e d:ℕ) (hd:d∈boundedRow p e):p∣d:=by
  obtain ⟨i,hi,hd'⟩:=Finset.mem_biUnion.mp hd
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd'
  have h:=Finset.mem_range.mp hi
  exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega:e-i≠0)) _

theorem bounded_pool_card (e:ℕ→ℕ):
    (boundedPool e).card ≤ ∑ p∈evenBasePrimes, 10*e p := by
  unfold boundedPool
  apply (Finset.card_biUnion_le).trans
  apply Finset.sum_le_sum
  intro p hp
  unfold boundedRow
  apply Finset.card_biUnion_le.trans
  calc
    (∑ i∈Finset.range (e p), (boundedLayer p (e p) i).card) ≤
        ∑ _i∈Finset.range (e p), 10 := Finset.sum_le_sum (fun i hi=>bounded_layer_card p (e p) i hp)
    _ = 10*e p := by simp [Nat.mul_comm]

theorem bounded_pool_geometry (B:ℕ) (e:ℕ→ℕ)
    (hlo:∀ p∈evenBasePrimes,90*p^(e p+1)<100*B)
    (hhi:∀ p∈evenBasePrimes,B<p^(e p+1)) (hB:1000≤B)
    (d:ℕ) (hd:d∈boundedPool e): (B+4)/5<d ∧ d<B ∧ Even d := by
  obtain ⟨p,hp,hd'⟩:=Finset.mem_biUnion.mp hd
  have h:=bounded_row_geometry B p (e p) hp (hlo p hp) (hhi p hp) hB d hd'
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem bounded_row_lift (B p:ℕ) (e:ℕ→ℕ) (hp:p∈evenBasePrimes)
    (hpos:0<e p) (hpw:p^(e p)≤B) (hlo:90*p^(e p+1)<100*B) (hhi:B<p^(e p+1)) (hB:1000≤B) (N:ℤ):
    ∃ T⊆boundedRow p (e p),(p:ℤ)^(e p)∣N+∑ d∈T,((evenD B/d:ℕ):ℤ) := by
  have hp':=evenBasePrime p hp
  apply complete_cofactor_lift (evenD B) p (e p) hp' (evenD_pos B) (evenD_val B p (e p) hp hpos hpw hhi)
    (boundedLayer p (e p)) (fun i d=>d/p^(e p-i)) N
  · intro i hi d hd
    have hg:=bounded_layer_geometry B p (e p) i hp hi hlo hhi hB d hd
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
    have hpow:0<p^(e p-i):=pow_pos hp'.pos _
    rw [Nat.mul_div_cancel_left _ hpow]
    obtain ⟨_,hklo,_,hnd⟩:=(bandK_props p (i+1) hp (by omega)).2 k hk
    refine ⟨by omega,Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hg.2.1.le⟩),rfl,?_⟩
    intro hz
    exact hnd p hp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  · intro i hi
    exact bounded_layer_cover p (e p) i hp

theorem bounded_cross_weight (B:ℕ) (e:ℕ→ℕ)
    (hpos:∀ p∈evenBasePrimes,0<e p) (hpw:∀ p∈evenBasePrimes,p^(e p)≤B)
    (hlo:∀ p∈evenBasePrimes,90*p^(e p+1)<100*B) (hhi:∀ p∈evenBasePrimes,B<p^(e p+1)) (hB:1000≤B)
    (p q:ℕ) (hp:p∈evenBasePrimes) (hq:q∈evenBasePrimes) (hne:p≠q)
    (d:ℕ) (hd:d∈boundedRow q (e q)):
    (p:ℤ)^(e p)∣((evenD B/d:ℕ):ℤ) := by
  have hg:=bounded_row_geometry B q (e q) hq (hlo q hq) (hhi q hq) hB d hd
  have hp':=evenBasePrime p hp
  have hcop:Nat.Coprime (p^(e p)) d:=(hp'.coprime_iff_not_dvd.mpr (hg.2.2.2 p hp hne)).pow_left _
  have hdiv:d∣evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hg.2.1.le⟩)
  have he:evenD B=d*(evenD B/d):=(Nat.mul_div_cancel' hdiv).symm
  have hm:p^(e p)∣evenD B:=(hp'.pow_dvd_iff_le_factorization (evenD_pos B).ne').mpr
    (by rw [evenD_val B p (e p) hp (hpos p hp) (hpw p hp) (hhi p hp)])
  rw [he] at hm
  exact_mod_cast hcop.dvd_of_dvd_mul_left hm

theorem bounded_joint_repair (B:ℕ) (e:ℕ→ℕ) (S:Finset ℕ)
    (hS:S⊆Finset.Icc ((B+4)/5) B) (hg:compactGapSafe S ((B+4)/5) B)
    (hpos:∀ p∈evenBasePrimes,0<e p) (hpw:∀ p∈evenBasePrimes,p^(e p)≤B)
    (hlo:∀ p∈evenBasePrimes,90*p^(e p+1)<100*B) (hhi:∀ p∈evenBasePrimes,B<p^(e p+1)) (hB:1000≤B)
    (hprot:∀ d∈boundedPool e,d-1∈S∧d+1∈S):
    ∃ T⊆boundedPool e,compactGapSafe ((S\boundedPool e)∪T) ((B+4)/5) B ∧
      ∀ p∈evenBasePrimes,(p:ℤ)^(e p)∣∑ d∈(S\boundedPool e)∪T,((evenD B/d:ℕ):ℤ) := by
  apply joint_menu_gap_lift S evenBasePrimes (fun p=>boundedRow p (e p)) ((B+4)/5) B _ (fun p=>(p:ℤ)^(e p)) hS hg
  · intro d hd
    have h:=bounded_pool_geometry B e hlo hhi hB d hd
    exact ⟨h.1,h.2.1,hprot d hd⟩
  · intro d hd he
    obtain ⟨k,hk⟩:=(bounded_pool_geometry B e hlo hhi hB d hd).2.2
    obtain ⟨l,hl⟩:=(bounded_pool_geometry B e hlo hhi hB (d+1) he).2.2
    omega
  · intro p hp q hq hn
    rw [Finset.disjoint_left]
    intro d hd hd'
    exact (bounded_row_geometry B q (e q) hq (hlo q hq) (hhi q hq) hB d hd').2.2.2 p hp hn (bounded_carrier p (e p) d hd)
  · intro p hp q hq hn d hd
    exact bounded_cross_weight B e hpos hpw hlo hhi hB p q hp hq hn d hd
  · intro p hp
    exact bounded_row_lift B p e hp (hpos p hp) (hpw p hp) (hlo p hp) (hhi p hp) hB _

#print axioms bounded_pool_card
#print axioms bounded_joint_repair
end Erdos287.FreeLayerLift.Expanded
