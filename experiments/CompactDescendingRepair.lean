import CompactDescendingSites
import CompactEvenMenuSupply
import CompactDescendingMenus
open scoped BigOperators
namespace Erdos287.FreeLayerLift.DescendingTopFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem genericD_val (F:DescendingTopFamily) (B p e:ℕ) (hp:p∈F.primes) (he:0<e)
    (hlo:p^e≤B) (hhi:B<p^(e+1)): (Erdos287.FreeLayerLift.evenD B).factorization p=e := by
  have hp':=F.prime p hp
  have hpw:p≤p^e:=by
    calc p=p^1:=by simp
         _≤p^e:=Nat.pow_le_pow_right hp'.pos (by omega)
  have hv:p^e∣Erdos287.FreeLayerLift.evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp'.two_le.trans hpw,hlo⟩)
  have h1:e≤(Erdos287.FreeLayerLift.evenD B).factorization p:=(hp'.pow_dvd_iff_le_factorization (Erdos287.FreeLayerLift.evenD_pos B).ne').mp hv
  have h2:¬e+1≤(Erdos287.FreeLayerLift.evenD B).factorization p:=by
    intro hh
    have hpow:p^(e+1)∣Erdos287.FreeLayerLift.evenD B:=(hp'.pow_dvd_iff_le_factorization (Erdos287.FreeLayerLift.evenD_pos B).ne').mpr hh
    obtain ⟨d,hd,hdiv⟩:=Erdos287.CompactPole.prime_power_lcm_carrier (Finset.Icc 2 B) p (e+1)
      hp' (by omega) (fun d hd=>by have :=Finset.mem_Icc.mp hd;omega) hpow
    have hle:=Nat.le_of_dvd (by have :=Finset.mem_Icc.mp hd;omega) hdiv
    have hlim: d≤B:=(Finset.mem_Icc.mp hd).2
    omega
  omega


noncomputable def boundedRow (F:DescendingTopFamily) (p e:ℕ) : Finset ℕ := (Finset.range e).biUnion (F.boundedLayer p e)
noncomputable def boundedPool (F:DescendingTopFamily) (e:ℕ→ℕ) : Finset ℕ := F.primes.biUnion (fun p=>F.boundedRow p (e p))

theorem bounded_row_geometry (F:DescendingTopFamily) (B p e:ℕ) (hp:p∈F.primes)
    (hlo:90*p^(e+1)<100*B) (hhi:B<p^(e+1)) (hB:1000≤B)
    (d:ℕ) (hd:d∈F.boundedRow p e) :
    (B+4)/5<d ∧ d<B ∧ Even d ∧ (∀ q:ℕ,q.Prime→p<q→¬q∣d) := by
  obtain ⟨i,hi,hd'⟩:=Finset.mem_biUnion.mp hd
  exact F.bounded_layer_geometry B p e i hp (Finset.mem_range.mp hi) hlo hhi hB d hd'

theorem bounded_carrier (F:DescendingTopFamily) (p e d:ℕ) (hd:d∈F.boundedRow p e):p∣d:=by
  obtain ⟨i,hi,hd'⟩:=Finset.mem_biUnion.mp hd
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd'
  have h:=Finset.mem_range.mp hi
  exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega:e-i≠0)) _

theorem bounded_pool_card (F:DescendingTopFamily) (e:ℕ→ℕ):
    (F.boundedPool e).card ≤ ∑ p∈F.primes, F.cap*e p := by
  unfold boundedPool
  apply (Finset.card_biUnion_le).trans
  apply Finset.sum_le_sum
  intro p hp
  unfold boundedRow
  apply Finset.card_biUnion_le.trans
  calc
    (∑ i∈Finset.range (e p), (F.boundedLayer p (e p) i).card) ≤
        ∑ _i∈Finset.range (e p), F.cap := Finset.sum_le_sum (fun i hi=>F.bounded_layer_card p (e p) i hp)
    _ = F.cap*e p := by simp [Nat.mul_comm]

theorem bounded_pool_geometry (F:DescendingTopFamily) (B:ℕ) (e:ℕ→ℕ)
    (hlo:∀ p∈F.primes,90*p^(e p+1)<100*B)
    (hhi:∀ p∈F.primes,B<p^(e p+1)) (hB:1000≤B)
    (d:ℕ) (hd:d∈F.boundedPool e): (B+4)/5<d ∧ d<B ∧ Even d := by
  obtain ⟨p,hp,hd'⟩:=Finset.mem_biUnion.mp hd
  have h:=F.bounded_row_geometry B p (e p) hp (hlo p hp) (hhi p hp) hB d hd'
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem bounded_row_lift (F:DescendingTopFamily) (B p:ℕ) (e:ℕ→ℕ) (hp:p∈F.primes)
    (hpos:0<e p) (hpw:p^(e p)≤B) (hlo:90*p^(e p+1)<100*B) (hhi:B<p^(e p+1)) (hB:1000≤B) (N:ℤ):
    ∃ T⊆F.boundedRow p (e p),(p:ℤ)^(e p)∣N+∑ d∈T,((Erdos287.FreeLayerLift.evenD B/d:ℕ):ℤ) := by
  have hp':=F.prime p hp
  apply complete_cofactor_lift (Erdos287.FreeLayerLift.evenD B) p (e p) hp' (Erdos287.FreeLayerLift.evenD_pos B) (genericD_val F B p (e p) hp hpos hpw hhi)
    (F.boundedLayer p (e p)) (fun i d=>d/p^(e p-i)) N
  · intro i hi d hd
    have hg:=F.bounded_layer_geometry B p (e p) i hp hi hlo hhi hB d hd
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
    have hpow:0<p^(e p-i):=pow_pos hp'.pos _
    rw [Nat.mul_div_cancel_left _ hpow]
    obtain ⟨_,hklo,_,hnd⟩:=(F.bandK_props p (i+1) hp (by omega)).2 k hk
    refine ⟨by omega,Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hg.2.1.le⟩),rfl,?_⟩
    intro hz
    exact hnd p hp' le_rfl ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  · intro i hi
    exact F.bounded_layer_cover p (e p) i hp

theorem bounded_cross_weight (F:DescendingTopFamily) (B:ℕ) (e:ℕ→ℕ)
    (hpos:∀ p∈F.primes,0<e p) (hpw:∀ p∈F.primes,p^(e p)≤B)
    (hlo:∀ p∈F.primes,90*p^(e p+1)<100*B) (hhi:∀ p∈F.primes,B<p^(e p+1)) (hB:1000≤B)
    (p q:ℕ) (hp:p∈F.primes) (hq:q∈F.primes) (hne:q<p)
    (d:ℕ) (hd:d∈F.boundedRow q (e q)):
    (p:ℤ)^(e p)∣((Erdos287.FreeLayerLift.evenD B/d:ℕ):ℤ) := by
  have hg:=F.bounded_row_geometry B q (e q) hq (hlo q hq) (hhi q hq) hB d hd
  have hp':=F.prime p hp
  have hcop:Nat.Coprime (p^(e p)) d:=(hp'.coprime_iff_not_dvd.mpr (hg.2.2.2 p hp' hne)).pow_left _
  have hdiv:d∣Erdos287.FreeLayerLift.evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hg.2.1.le⟩)
  have he:Erdos287.FreeLayerLift.evenD B=d*(Erdos287.FreeLayerLift.evenD B/d):=(Nat.mul_div_cancel' hdiv).symm
  have hm:p^(e p)∣Erdos287.FreeLayerLift.evenD B:=(hp'.pow_dvd_iff_le_factorization (Erdos287.FreeLayerLift.evenD_pos B).ne').mpr
    (by rw [genericD_val F B p (e p) hp (hpos p hp) (hpw p hp) (hhi p hp)])
  rw [he] at hm
  exact_mod_cast hcop.dvd_of_dvd_mul_left hm

theorem bounded_joint_repair (F:DescendingTopFamily) (B:ℕ) (e:ℕ→ℕ) (S:Finset ℕ)
    (hS:S⊆Finset.Icc ((B+4)/5) B) (hg:compactGapSafe S ((B+4)/5) B)
    (hpos:∀ p∈F.primes,0<e p) (hpw:∀ p∈F.primes,p^(e p)≤B)
    (hlo:∀ p∈F.primes,90*p^(e p+1)<100*B) (hhi:∀ p∈F.primes,B<p^(e p+1)) (hB:1000≤B)
    (hprot:∀ d∈F.boundedPool e,d-1∈S∧d+1∈S):
    ∃ T⊆F.boundedPool e,compactGapSafe ((S\F.boundedPool e)∪T) ((B+4)/5) B ∧
      ∀ p∈F.primes,(p:ℤ)^(e p)∣∑ d∈(S\F.boundedPool e)∪T,((Erdos287.FreeLayerLift.evenD B/d:ℕ):ℤ) := by
  apply descending_menu_gap_lift S F.primes (fun p=>F.boundedRow p (e p)) ((B+4)/5) B _ (fun p=>(p:ℤ)^(e p)) hS hg
  · intro d hd
    have h:=F.bounded_pool_geometry B e hlo hhi hB d hd
    exact ⟨h.1,h.2.1,hprot d hd⟩
  · intro d hd he
    obtain ⟨k,hk⟩:=(F.bounded_pool_geometry B e hlo hhi hB d hd).2.2
    obtain ⟨l,hl⟩:=(F.bounded_pool_geometry B e hlo hhi hB (d+1) he).2.2
    omega
  · intro p hp q hq hn
    rw [Finset.disjoint_left]
    intro d hd hd'
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · exact (F.bounded_row_geometry B p (e p) hp (hlo p hp) (hhi p hp) hB d hd).2.2.2 q (F.prime q hq) hlt (F.bounded_carrier q (e q) d hd')
    · exact (F.bounded_row_geometry B q (e q) hq (hlo q hq) (hhi q hq) hB d hd').2.2.2 p (F.prime p hp) hlt (F.bounded_carrier p (e p) d hd)
  · intro p hp q hq hn d hd
    exact F.bounded_cross_weight B e hpos hpw hlo hhi hB p q hp hq hn d hd
  · intro p hp R
    exact F.bounded_row_lift B p e hp (hpos p hp) (hpw p hp) (hlo p hp) (hhi p hp) hB R

#print axioms bounded_pool_card
#print axioms bounded_joint_repair
end Erdos287.FreeLayerLift.DescendingTopFamily
