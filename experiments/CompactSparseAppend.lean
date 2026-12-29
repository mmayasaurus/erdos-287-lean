import CompactGenericUnconditional
import CompactDistinctEnergy
open scoped BigOperators
namespace Erdos287.FreeLayerLift.TopMenuFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def oldProduct (F:TopMenuFamily):ℕ := ∏ q∈F.primes,q

theorem oldProduct_pos (F:TopMenuFamily):0<F.oldProduct:=Finset.prod_pos (fun q hq=>(F.prime q hq).pos)
theorem oldProduct_dvd (F:TopMenuFamily) (q:ℕ) (hq:q∈F.primes):q∣F.oldProduct:=Finset.dvd_prod_of_mem id hq

def sparseMenu (F:TopMenuFamily) (p:ℕ):Finset ℕ :=
  (Finset.Ico (p/(6*F.oldProduct)+1) (p/(3*F.oldProduct))).image (fun t=>2+2*F.oldProduct*t)

theorem sparseMenu_props (F:TopMenuFamily) (p:ℕ) (hp:100*F.oldProduct≤p) :
    ∀ k∈F.sparseMenu p,Even k ∧ 49*p≤200*k ∧ 100*k≤90*p ∧
      (∀ q∈F.primes,¬q∣k) ∧ 0<k ∧ k<p := by
  intro k hk
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hk
  let M:=F.oldProduct
  have hM:0<M:=F.oldProduct_pos
  change 100*M≤p at hp
  obtain ⟨ht1,ht2⟩:=Finset.mem_Ico.mp ht
  change p/(6*M)+1≤t at ht1
  change t<p/(3*M) at ht2
  have hl:= (Nat.le_div_iff_mul_le (show 0<6*M by omega)).1 (show p/(6*M)≤p/(6*M) by rfl)
  have hhi: p<(p/(6*M)+1)*(6*M):=(Nat.div_lt_iff_lt_mul (show 0<6*M by omega)).1 (by omega)
  have h1:=Nat.mul_le_mul_right (6*M) ht1
  have h2:=Nat.mul_le_mul_right (3*M) (show t≤p/(3*M) by omega)
  have h3:=Nat.div_mul_le_self p (3*M)
  change Even (2+2*M*t) ∧ 49*p≤200*(2+2*M*t) ∧ 100*(2+2*M*t)≤90*p ∧
    (∀ q∈F.primes,¬q∣2+2*M*t) ∧ 0<2+2*M*t ∧ 2+2*M*t<p
  refine ⟨⟨1+M*t,by ring⟩,by nlinarith,by nlinarith,?_,by positivity,by nlinarith⟩
  intro q hq hd
  have hqM:q∣M:=F.oldProduct_dvd q hq
  have hdiv:q∣2*M*t:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqM 2) t
  have hh:q∣2:=(Nat.dvd_add_iff_left hdiv).mpr hd
  have hq2:=Nat.le_of_dvd (by decide:0<2) hh
  have hqmin:=F.min_prime q hq
  omega

theorem sparseMenu_card (F:TopMenuFamily) (p:ℕ):
    (F.sparseMenu p).card=p/(3*F.oldProduct)-(p/(6*F.oldProduct)+1) := by
  unfold sparseMenu
  have hM:=F.oldProduct_pos
  rw [Finset.card_image_of_injOn]
  · exact Nat.card_Ico _ _
  · intro a ha b hb h
    change 2+2*F.oldProduct*a=2+2*F.oldProduct*b at h
    exact Nat.eq_of_mul_eq_mul_left (show 0<2*F.oldProduct by positivity) (by omega)

noncomputable def appendPrime (F:TopMenuFamily) (p:ℕ) (hp:p.Prime)
    (hm:100*F.oldProduct≤p) (hlarge:∀ q∈F.primes,q<p) (hmin:13≤p)
    (hfull:∀ r:ZMod p,∃ T⊆F.sparseMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r):TopMenuFamily := by
  classical
  have hnot:p∉F.primes:=fun h=> (Nat.lt_irrefl p) (hlarge p h)
  refine ⟨insert p F.primes,fun q=>if q=p then F.sparseMenu p else F.menu q,
    max F.cap (F.sparseMenu p).card,?_,?_,?_,?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact hp
    · exact F.prime q h
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact hmin
    · exact F.min_prime q h
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · simp only [if_pos rfl]
      refine ⟨le_max_right _ _,?_⟩
      intro k hk
      obtain ⟨he,hl,hu,hc,hk0,hkp⟩:=F.sparseMenu_props q hm k hk
      refine ⟨he,hl,hu,?_⟩
      intro a ha hd
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact (not_le_of_gt hkp) (Nat.le_of_dvd hk0 hd)
      · exact hc a ha hd
    · have hne:q≠p:=ne_of_lt (hlarge q h)
      simp only [if_neg hne]
      refine ⟨(F.top_props q h).1.trans (le_max_left _ _),?_⟩
      intro k hk
      obtain ⟨he,hl,hu,hc⟩:=(F.top_props q h).2 k hk
      refine ⟨he,hl,hu,?_⟩
      intro a ha hd
      rcases Finset.mem_insert.mp ha with rfl|ha
      · have hqmin:=F.min_prime q h
        have hk0:0<k:=by omega
        have hkp:k<a:=by have :=hlarge q h;omega
        exact (not_le_of_gt hkp) (Nat.le_of_dvd hk0 hd)
      · exact hc a ha hd
  · intro q hq r
    rcases Finset.mem_insert.mp hq with rfl|h
    · simpa using hfull r
    · simpa [ne_of_lt (hlarge q h)] using F.full q h r

theorem appendPrime_card (F:TopMenuFamily) (p:ℕ) (hp:p.Prime)
    (hm:100*F.oldProduct≤p) (hlarge:∀ q∈F.primes,q<p) (hmin:13≤p)
    (hfull:∀ r:ZMod p,∃ T⊆F.sparseMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r):
    (F.appendPrime p hp hm hlarge hmin hfull).primes.card=F.primes.card+1:=by
  change (insert p F.primes).card=_
  exact Finset.card_insert_of_notMem (fun h=>(Nat.lt_irrefl p) (hlarge p h))

#print axioms sparseMenu_props
#print axioms appendPrime_card
end Erdos287.FreeLayerLift.TopMenuFamily
