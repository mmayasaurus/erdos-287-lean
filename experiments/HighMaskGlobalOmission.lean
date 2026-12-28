import HighPrimeAllOmissionAggregate
import ThresholdLCMDivisor
import PrimeAvoidanceMoments
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 2000000
/-- No inactive denominator can be omitted by a maximal mask.
The remaining omissions lie in a high prime-power row. -/
theorem maximal_high_mask_hole_active (M B a d:ℕ) (A:Finset ℕ)
    (hB:B≤M) (hB0:0<B) (ha:0<a) (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hmax:∀ S⊆Finset.Icc a M,compactGapSafe S a M→
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)→S.card≤A.card)
    (hd:d∈Finset.Icc a M\A):
    ∃ p j:ℕ,p.Prime∧0<j∧B<p^j∧p^j≤M∧p^j∣d := by
  have hd0:0<d:=ha.trans_le (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1).1
  have hdM: d≤M:=(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1).2
  have hnot:d∉A:=(Finset.mem_sdiff.mp hd).2
  have hactive:¬Nat.lcmUpto M/Nat.lcmUpto B∣Nat.lcmUpto M/d:=by
    intro hz
    have hh:Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈insert d A,Nat.lcmUpto M/x:=by
      rw [Finset.sum_insert hnot]
      exact dvd_add hz hpass
    have hgeo:compactGapSafe (insert d A) a M:=by
      exact ⟨Finset.mem_insert_of_mem hg.1,Finset.mem_insert_of_mem hg.2.1,fun x hx hxM=>(hg.2.2 x hx hxM).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem⟩
    have hc:=hmax (insert d A) (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hd).1,hA⟩) hgeo hh
    rw [Finset.card_insert_of_notMem hnot] at hc
    omega
  have h:=mt (threshold_lcm_preserved M B d hB ⟨hd0,hdM⟩) hactive
  push_neg at h
  obtain ⟨p,hpr,hpB⟩:=h
  let j:=d.factorization p
  have hdv:p^j∣d:=(hpr.pow_dvd_iff_le_factorization hd0.ne').2 le_rfl
  have hj:0<j:=by
    by_contra! hh
    have hj0:j=0:=by omega
    change B<p^j at hpB
    rw [hj0,pow_zero] at hpB
    omega
  exact ⟨p,j,hpr,hj,hpB,(Nat.le_of_dvd hd0 hdv).trans hdM,hdv⟩

#print axioms maximal_high_mask_hole_active
end Erdos287

namespace Erdos287
/-- Above a fixed power-separated cutoff every high congruence
that has a gap-safe passing mask also has one with arbitrarily
small global omission density. All high rows are included. -/
theorem eventual_global_high_mask_omission (R:ℕ) (hR:0<R):
    ∀ᶠ n:ℕ in atTop,∀ M B a:ℕ,
      0<M→0<a→B≤M→M≤B*B→2^(n/2)≤B→n=Nat.log 2 M→M^11<B^20→
      ∀ A:Finset ℕ,A⊆Finset.Icc a M→compactGapSafe A a M→
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)→
      (∀ S⊆Finset.Icc a M,compactGapSafe S a M→
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)→S.card≤A.card)→
      R*(Finset.Icc a M\A).card≤M := by
  filter_upwards [eventual_high_prime_all_aggregate (2*R) (by omega),eventually_proper_power_budget (2*R)] with n hprime hpower
  intro M B a hM ha hB hBsq hBlo hlog hsep A hA hg hpass hmax
  classical
  let H:=Finset.Icc a M\A
  let P:=(Nat.primesLE M).filter (fun p=>B<p)
  let Q:=(Finset.Icc 1 M).filter (fun q=>B<q ∧ ∃ p j:ℕ,p.Prime∧2≤j∧q=p^j)
  let F:=fun q=>H.filter (fun d=>q∣d∧0<d)
  have hP:∀ p∈P,p.Prime∧B<p∧p≤M:=by
    intro p hp
    obtain ⟨h1,h2⟩:=Finset.mem_filter.mp hp
    have h3:=Nat.mem_primesLE.mp h1
    exact ⟨h3.2,h2,h3.1⟩
  have hpbound:=hprime M B a hM hB hBsq hBlo hlog A P hA hg hpass hmax hP
  have hQ:∀ q∈Q,∃ p j:ℕ,2≤p∧2≤j∧q=p^j∧q≤M:=by
    intro q hq
    obtain ⟨hI,hb,p,j,hpr,hj,he⟩:=Finset.mem_filter.mp hq
    exact ⟨p,j,hpr.two_le,hj,he,(Finset.mem_Icc.mp hI).2⟩
  have hQbound:∀ q∈Q,M^11<q^20:=by
    intro q hq
    exact hsep.trans_le (Nat.pow_le_pow_left (Finset.mem_filter.mp hq).2.1.le _)
  have hpowbound:=hpower Q M hM hlog hQ hQbound
  have hlocal:∀ q∈Q,(F q).card≤M/q:=by
    intro q hq
    have hq0:0<q:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    rw [←multiple_count_Icc M q hq0]
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hdH,hdiv,hd0⟩:=Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd0,(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hdH).1).2⟩,hdiv⟩
  have hcnt:(Q.biUnion F).card≤∑ q∈Q,M/q:=Finset.card_biUnion_le.trans (Finset.sum_le_sum hlocal)
  have hsub:H⊆(P.biUnion F)∪(Q.biUnion F):=by
    intro d hd
    obtain ⟨p,j,hpr,hj,hpow,hpowM,hdiv⟩:=maximal_high_mask_hole_active M B a d A hB ((pow_pos (by decide:0<2) (n/2)).trans_le hBlo) ha hA hg hpass hmax hd
    have hd0:0<d:=ha.trans_le (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1).1
    by_cases h:j=1
    · subst j
      simp only [pow_one] at hpow hpowM hdiv
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpowM,hpr⟩,hpow⟩,Finset.mem_filter.mpr ⟨hd,hdiv,hd0⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p^j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pow_pos hpr.pos _,hpowM⟩,hpow,p,j,hpr,by omega,rfl⟩,Finset.mem_filter.mpr ⟨hd,hdiv,hd0⟩⟩)
  have htotal:H.card≤(P.biUnion F).card+(Q.biUnion F).card:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hp':(2*R)*(P.biUnion F).card≤M:=by exact_mod_cast hpbound
  have hq':(2*R)*(Q.biUnion F).card≤M:=(Nat.mul_le_mul_left _ hcnt).trans hpowbound
  nlinarith only [Nat.mul_le_mul_left R htotal,hp',hq']
#print axioms eventual_global_high_mask_omission
end Erdos287
