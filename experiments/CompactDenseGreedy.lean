import CompactDenseTopMenu
import GreedyResidueExpansion
open scoped BigOperators Pointwise
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem majorityPairFull (p:ℕ) (hp:p.Prime) [NeZero p] (T:Finset (ZMod p))
    (hz:0∉T) (k:ℕ) (hsize:2*k<T.card)
    (hcap:p≤1+8*(T.card-2*k)) (hpow:p*16^k<2*17^k):
    subsetSums T=Finset.univ := by
  classical
  have hc:p≤1+8*(T.card-k):=by
    have h:=Nat.mul_le_mul_left 8 (show T.card-2*k≤T.card-k by omega)
    omega
  obtain ⟨A,hA,hAc,ha⟩:=greedy_majority hp T hz 8 k (by decide) (by omega) hc hpow
  let U:=T\A
  have hU:U.card=T.card-A.card:=Finset.card_sdiff_of_subset hA
  have hu:0∉U:=fun h=>hz (Finset.mem_sdiff.mp h).1
  have hc':p≤1+8*(U.card-k):=by
    have h:=Nat.mul_le_mul_left 8 (show T.card-2*k≤U.card-k by omega)
    omega
  obtain ⟨B,hB,hBc,hb⟩:=greedy_majority hp U hu 8 k (by decide) (by omega) hc' hpow
  have hd:Disjoint A B:=Finset.disjoint_left.mpr (fun d hd hB'=> (Finset.mem_sdiff.mp (hB hB')).2 hd)
  have hsum:subsetSums A+subsetSums B⊆subsetSums T:=by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hz
    obtain ⟨C,hC,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨D,hD,rfl⟩:=Finset.mem_image.mp hb
    have hC':C⊆A:=Finset.mem_powerset.mp hC
    have hD':D⊆B:=Finset.mem_powerset.mp hD
    have hcd:=hd.mono hC' hD'
    refine Finset.mem_image.mpr ⟨C∪D,Finset.mem_powerset.mpr (Finset.union_subset (hC'.trans hA) (hD'.trans (hB.trans Finset.sdiff_subset))),?_⟩
    rw [Finset.sum_union hcd]
  have hh:=ZMod.cauchy_davenport hp (subsetSums_nonempty A) (subsetSums_nonempty B)
  have hpfull:p≤(subsetSums A+subsetSums B).card:=by
    rw [min_eq_left (by omega)] at hh
    exact hh
  apply Finset.eq_univ_of_card
  have hle:=Finset.card_le_univ (subsetSums T)
  rw [ZMod.card] at hle
  simpa [ZMod.card] using hle.antisymm (hpfull.trans (Finset.card_le_card hsum))

theorem full_dense_greedy (p:ℕ) (hp:p.Prime)
    (hsize:2*(p/16)<(denseTopMenu p).card)
    (hcap:p≤1+8*((denseTopMenu p).card-2*(p/16)))
    (hpow:p*16^(p/16)<2*17^(p/16)) (h13:13≤p):
    ∀ r:ZMod p,∃ T⊆denseTopMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  letI : NeZero p:=⟨hp.ne_zero⟩
  letI : Fact p.Prime:=⟨hp⟩
  let J:=denseTopMenu p
  let f:=fun k:ℕ=>(k:ZMod p)⁻¹
  let A:=J.image f
  have hinj:Set.InjOn f (↑J:Set ℕ):=by
    intro a ha b hb h
    have h1: a<p:=(denseTop_props p h13 a ha).2.2.2.2.2
    have h2: b<p:=(denseTop_props p h13 b hb).2.2.2.2.2
    change (a:ZMod p)⁻¹=(b:ZMod p)⁻¹ at h
    have he:=inv_injective h
    have he':a%p=b%p:=(ZMod.natCast_eq_natCast_iff' a b p).mp he
    simpa [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] using he'
  have hc:A.card=J.card:=Finset.card_image_of_injOn hinj
  have hzero:0∉A:=by
    intro hz
    obtain ⟨k,hk,h⟩:=Finset.mem_image.mp hz
    have hk':=(denseTop_props p h13 k hk).2.2.2.2
    change (k:ZMod p)⁻¹=0 at h
    have hdiv:p∣k:=(ZMod.natCast_eq_zero_iff _ _).mp (inv_eq_zero.mp h)
    exact (not_le_of_gt hk'.2) (Nat.le_of_dvd hk'.1 hdiv)
  have hfull:=majorityPairFull p hp A hzero (p/16) (by rw [hc];exact hsize) (by rw [hc];exact hcap) hpow
  intro r
  have hr:r∈subsetSums A:=by rw [hfull];exact Finset.mem_univ _
  obtain ⟨R,hR,hr⟩:=Finset.mem_image.mp hr
  let T:=J.filter (fun k=>f k∈R)
  have hT:T⊆J:=Finset.filter_subset _ _
  have hEq:T.image f=R:=by
    ext z
    constructor
    · intro hz
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hk).2
    · intro hz
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp (Finset.mem_powerset.mp hR hz)
      exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,hz⟩,rfl⟩
  refine ⟨T,hT,?_⟩
  rw [←hEq,Finset.sum_image (hinj.mono hT)] at hr
  exact hr

#print axioms full_dense_greedy
end Erdos287.FreeLayerLift
