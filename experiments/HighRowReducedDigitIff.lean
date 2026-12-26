import ExactValuationReserve
open scoped BigOperators
namespace Erdos287

/-- A row's low valuation layers which have sufficiently many
isolated sites may be removed from the coupled search entirely.
The top mask and protected sites carry all remaining restrictions. -/
theorem high_row_reduced_digit_iff (I C U:Finset ℕ) (M a p h t:ℕ)
    (hp:p.Prime) (hh:1≤h) (ht:h≤t) (hte:t≤Nat.log p M+1)
    (ha:0<a) (hI:I=Finset.Icc a M)
    (hU:U⊆C) (hC:C⊆highRow I (fun _=>p^h) p)
    (hwide:∀ j,h≤j→j<t→a+p^j*(2*(p+C.card)+1)<M) :
    let R:=highRow I (fun _=>p^h) p
    let B:=C∪R.filter (fun n=>p^t∣n)
    (∃ S⊆R\C,p^(Nat.log p M+1-h)∣∑ n∈U∪S,Nat.lcmUpto M/n) ↔
    (∃ T⊆B\C,p^(Nat.log p M+1-t)∣∑ n∈U∪T,Nat.lcmUpto M/n) := by
  classical
  dsimp only
  let R:=highRow I (fun _=>p^h) p
  let B:=C∪R.filter (fun n=>p^t∣n)
  let D:=Nat.lcmUpto M
  have hBR:B⊆R:=Finset.union_subset hC (Finset.filter_subset _ _)
  constructor
  · rintro ⟨S,hS,hpass⟩
    let T:=S∩B
    have hT:T⊆B\C:=by
      intro n hn
      obtain ⟨hnS,hnB⟩:=Finset.mem_inter.mp hn
      exact Finset.mem_sdiff.mpr ⟨hnB,(Finset.mem_sdiff.mp (hS hnS)).2⟩
    refine ⟨T,hT,?_⟩
    have hST:T⊆S:=Finset.inter_subset_left
    have hsum:=Finset.sum_sdiff (f:=fun n=>D/n) hST
    have hzero:p^(Nat.log p M+1-t)∣∑ n∈S\T,D/n:=by
      apply Finset.dvd_sum
      intro n hn
      obtain ⟨hnS,hnT⟩:=Finset.mem_sdiff.mp hn
      have hnR: n∈R:=(Finset.mem_sdiff.mp (hS hnS)).1
      have hnI: n∈I:=(Finset.mem_filter.mp hnR).1
      have hnB:n∉B:=fun hb=>hnT (Finset.mem_inter.mpr ⟨hnS,hb⟩)
      have hnd:¬p^t∣n:=fun hd=>hnB (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnR,hd⟩))
      have hnpos:0<n ∧ n≤M:=by rw [hI] at hnI;exact ⟨ha.trans_le (Finset.mem_Icc.mp hnI).1,(Finset.mem_Icc.mp hnI).2⟩
      by_cases he:t=Nat.log p M+1
      · simp [he]
      · rw [show Nat.log p M+1-t=Nat.log p M-t+1 by omega]
        exact off_high_row_weight_dvd M p t n hp (hh.trans ht) (by omega) hnpos hnd
    have hdUS:Disjoint U S:=Finset.disjoint_left.mpr (fun n hnU hnS=>(Finset.mem_sdiff.mp (hS hnS)).2 (hU hnU))
    have hdp:p^(Nat.log p M+1-t)∣∑ n∈U∪S,D/n:=dvd_trans (pow_dvd_pow p (by omega)) hpass
    rw [Finset.sum_union hdUS,←hsum,←add_assoc,add_comm (∑ n∈U,D/n) (∑ n∈S\T,D/n),add_assoc] at hdp
    rw [Finset.sum_union (hdUS.mono_right hST)]
    exact (Nat.dvd_add_iff_right hzero).mpr hdp
  · rintro ⟨T,hT,hpass⟩
    have hTR:T⊆R\C:=fun n hn=>Finset.mem_sdiff.mpr ⟨hBR (Finset.mem_sdiff.mp (hT hn)).1,(Finset.mem_sdiff.mp (hT hn)).2⟩
    have hex:∀ j:ℕ,∃ J:Finset ℕ,h≤j→j<t→p≤J.card+1 ∧ Disjoint J C ∧ ∀ n∈J,a<n ∧ n<M ∧ n.factorization p=j:=by
      intro j
      by_cases h1:h≤j
      · by_cases h2:j<t
        · obtain ⟨J,hc,hd,hs⟩:=exact_valuation_free_pool a M p j C.card C hp le_rfl (hwide j h1 h2)
          exact ⟨J,fun _ _=>⟨hc,hd,hs⟩⟩
        · exact ⟨∅,fun _ hh=>False.elim (h2 hh)⟩
      · exact ⟨∅,fun hh _=>False.elim (h1 hh)⟩
    choose J hJ using hex
    let N:=∑ n∈U∪T,D/n
    obtain ⟨S,hS,hpass'⟩:=high_valuation_sweep M p h t J hp hh ht hte
      (fun j hj hjt n hn=>by obtain ⟨hl,hu,hv⟩:=(hJ j hj hjt).2.2 n hn;exact ⟨by omega,hu.le,hv⟩)
      (fun j hj hjt=>(hJ j hj hjt).1) N hpass
    have hSR:S⊆R\C:=by
      intro n hn
      obtain ⟨j,hj,hjn⟩:=Finset.mem_biUnion.mp (hS hn)
      obtain ⟨hl,hu,hv⟩:=(hJ j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).2.2 n hjn
      have hnI:n∈I:=by rw [hI];exact Finset.mem_Icc.mpr ⟨hl.le,hu.le⟩
      have hd:p^h∣n:=(hp.pow_dvd_iff_le_factorization (show n≠0 by omega)).mpr (by have hh:=Finset.mem_Ico.mp hj; omega)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hnI,hd⟩,fun hnc=>Finset.disjoint_left.mp (hJ j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).2.1 hjn hnc⟩
    have hdis:Disjoint (U∪T) S:=by
      apply Finset.disjoint_left.mpr
      intro n hnUT hnS
      rcases Finset.mem_union.mp hnUT with hnU|hnT
      · exact (Finset.mem_sdiff.mp (hSR hnS)).2 (hU hnU)
      · have hnB: n∈B:=(Finset.mem_sdiff.mp (hT hnT)).1
        rcases Finset.mem_union.mp hnB with hnC|hnTop
        · exact (Finset.mem_sdiff.mp (hSR hnS)).2 hnC
        · obtain ⟨j,hj,hnJ⟩:=Finset.mem_biUnion.mp (hS hnS)
          have hv: n.factorization p=j:=((hJ j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).2.2 n hnJ).2.2
          have hn0:0<n:=by have hh:=((hJ j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).2.2 n hnJ).1;omega
          have ht':t≤n.factorization p:=(hp.pow_dvd_iff_le_factorization hn0.ne').mp (Finset.mem_filter.mp hnTop).2
          have hh:=Finset.mem_Ico.mp hj; omega
    refine ⟨T∪S,Finset.union_subset hTR hSR,?_⟩
    rw [←Finset.union_assoc,Finset.sum_union hdis]
    exact hpass'
#print axioms high_row_reduced_digit_iff
end Erdos287
