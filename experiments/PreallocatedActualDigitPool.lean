import ProtectedAllDigitReserve
open scoped BigOperators
namespace Erdos287

/-- Preallocate actual sieved representatives even after accounting
for all high-row contacts. A slightly larger explicit reserve
budget is enough for the subsequent arbitrary baseline path. -/
theorem preallocated_actual_digit_pool (P I F:Finset ℕ) (h:ℕ→ℕ) (a M B:ℕ)
    (hI:I=Finset.Icc a M) (ha:0<a)
    (hp:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M ∧ p≤B)
    (hF:F⊆highCarrierSupport I P (fun p=>p^h p))
    (hbudget:∀ p∈P,∀ (j:ℕ), (0<j)→(j<h p) →
      ∃ X:ℕ,a+p^j*p*X<M ∧
      ((2*(∑ q∈P,(h q-1))+1+∑ q∈P.erase p,2*(M/(p^j*q^h q)+1):ℕ):ℚ)
        ≤(X:ℚ)/((P.erase p).card+1:ℕ)-(2:ℚ)^(P.erase p).card) :
    ∃ Pool:ℕ→ℕ→ℕ→Finset ℕ,∃ R:Finset ℕ,
      R.card≤(2*(∑ p∈P,(h p-1))+1)*B*∑ p∈P,(h p-1) ∧
      Disjoint R (highCarrierSupport I P (fun p=>p^h p)) ∧
      ∀ p∈P,∀ (j:ℕ), (0<j)→(j<h p)→∀ (r:ℕ),(0<r)→(r<p)→
      2*(∑ p∈P,(h p-1))<(Pool p j r).card ∧
      ∀ n∈Pool p j r,a<n ∧ n<M ∧ n∈R ∧ n-1∉F ∧ n+1∉F ∧
        (∀ q∈P,q≠p→¬q∣n) ∧ ∃ c:ℕ,n=p^j*c ∧ c%p=r := by
  classical
  let H:=highCarrierSupport I P (fun p=>p^h p)
  let J:=∑ p∈P,(h p-1)
  let good:=fun p j r:ℕ=>(Finset.Icc (a+1) (M-1)).filter
    (fun n=>n-1∉F ∧ n+1∉F ∧ (∀ q∈P,q≠p→¬q∣n) ∧ ∃ c:ℕ,n=p^j*c ∧ c%p=r)
  have hgood:∀ p∈P,∀ (j:ℕ),(0<j)→(j<h p)→∀ (r:ℕ),(0<r)→(r<p)→
    2*J+1≤(good p j r).card:=by
    intro p hpP j hj hjh r hr hrp
    have hprime:=(hp p hpP).1
    let d:=p^j
    let Q:=fun q=>q^h q
    let V:=∑ q∈P.erase p,2*(M/(d*Q q)+1)
    obtain ⟨X,hwide,hb⟩:=hbudget p hpP j hj hjh
    obtain ⟨S,hSc,hsite⟩:=actual_sieved_digit_pool a M p j r X (2*J+1+V) (P.erase p) hprime
      (fun q hq=>⟨(hp q (Finset.mem_erase.mp hq).2).1,(Finset.mem_erase.mp hq).1⟩) ⟨hr,hrp⟩ hwide hb
    let T:=S.filter (fun n=>n-1∈F ∨ n+1∈F)
    have hd:1<d:=by
      have hh:p^1≤p^j:=Nat.pow_le_pow_right hprime.pos hj
      exact hprime.one_lt.trans_le (by simpa [d] using hh)
    have hQ:∀ q∈P.erase p,0<Q q ∧ d.Coprime (Q q):=by
      intro q hq
      refine ⟨pow_pos (hp q (Finset.mem_erase.mp hq).2).1.pos _,?_⟩
      exact (((Nat.coprime_primes hprime (hp q (Finset.mem_erase.mp hq).2).1).mpr (Finset.mem_erase.mp hq).1.symm).pow_left _).pow_right _
    have hF':∀ n∈F,d∣n ∨ ∃ q∈P.erase p,Q q∣n:=by
      intro n hn
      obtain ⟨q,hq,hnq⟩:=Finset.mem_biUnion.mp (hF hn)
      have hdiv:Q q∣n:=(Finset.mem_filter.mp hnq).2
      by_cases he:q=p
      · subst q
        exact Or.inl (dvd_trans (pow_dvd_pow p hjh.le) hdiv)
      · exact Or.inr ⟨q,Finset.mem_erase.mpr ⟨he,hq⟩,hdiv⟩
    have hT:∀ n∈T,0<n ∧ n≤M ∧ d∣n:=by
      intro n hn
      obtain ⟨hl,hu,c,he,_,_,_⟩:=hsite n (Finset.mem_filter.mp hn).1
      exact ⟨by omega,hu.le,⟨c,he⟩⟩
    have hblock:∀ n∈T,∃ q∈P.erase p,Q q∣n-1 ∨ Q q∣n+1:=by
      intro n hn
      have hn0:0<n:=(hT n hn).1
      have hnd:d∣n:=(hT n hn).2.2
      rcases (Finset.mem_filter.mp hn).2 with hl|hu
      · rcases hF' _ hl with h|h
        · have hh:=Nat.dvd_sub hnd h
          rw [show n-(n-1)=1 by omega] at hh
          exact False.elim ((not_le_of_gt hd) (Nat.le_of_dvd (by decide) hh))
        · obtain ⟨q,hq,hh⟩:=h
          exact ⟨q,hq,Or.inl hh⟩
      · rcases hF' _ hu with h|h
        · have hh:=Nat.dvd_sub h hnd
          simp at hh
          exact False.elim ((ne_of_gt hd) hh)
        · obtain ⟨q,hq,hh⟩:=h
          exact ⟨q,hq,Or.inr hh⟩
    have hTc:T.card≤V:=joint_high_contact_budget T (P.erase p) Q d M (by omega) hQ hT hblock
    have hsub:S\T⊆good p j r:=by
      intro n hn
      obtain ⟨hnS,hnT⟩:=Finset.mem_sdiff.mp hn
      obtain ⟨hl,hu,c,hnc,hmod,hcC,hnC⟩:=hsite n hnS
      have hnF1:n-1∉F:=fun hh=>hnT (Finset.mem_filter.mpr ⟨hnS,Or.inl hh⟩)
      have hnF2:n+1∉F:=fun hh=>hnT (Finset.mem_filter.mpr ⟨hnS,Or.inr hh⟩)
      have hq:∀ q∈P,q≠p→¬q∣n:=by
        intro q hq hne hdvd
        have hdiv:q∣∏ q∈P.erase p,q:=Finset.dvd_prod_of_mem (fun q=>q) (Finset.mem_erase.mpr ⟨hne,hq⟩)
        exact ((hp q hq).1.coprime_iff_not_dvd.mp (hnC.coprime_dvd_right hdiv).symm) hdvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hnF1,hnF2,hq,c,hnc,hmod⟩
    have hcard:=Finset.card_sdiff_add_card_inter S T
    have hInt:(S∩T).card≤T.card:=Finset.card_le_card Finset.inter_subset_right
    exact (show 2*J+1≤(S\T).card by omega).trans (Finset.card_le_card hsub)
  obtain ⟨Pool,R,hR,hPool⟩:=preallocate_all_digits P h B good (fun p hp'=>(hp p hp').2.2.2) hgood
  -- Replace the abstract R by the actual union of selected pools;
  -- preallocation's proof only guarantees containment, so intersect
  -- with the complement of high support.
  let R':=R\H
  have hdis:Disjoint R' H:=Finset.disjoint_left.mpr (fun n hn hh=>(Finset.mem_sdiff.mp hn).2 hh)
  refine ⟨Pool,R',(Finset.card_le_card Finset.sdiff_subset).trans hR,hdis,?_⟩
  intro p hpP j hj hjh r hr hrp
  obtain ⟨hc,hsub,hsubR⟩:=hPool p hpP j hj hjh r hr hrp
  refine ⟨by omega,?_⟩
  intro n hn
  obtain ⟨hnI,hnF1,hnF2,hnq,c,hnc,hmod⟩:=Finset.mem_filter.mp (hsub hn)
  obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hnI
  have hn0:0<n:=by omega
  have hc0:0<c:=by
    by_contra! h
    have he:c=0:=by omega
    rw [he,mul_zero] at hnc
    omega
  have hcop:c.Coprime p:=( (hp p hpP).1.coprime_iff_not_dvd.mpr (fun hd=>by have hh:=Nat.dvd_iff_mod_eq_zero.mp hd;omega)).symm
  have hv:n.factorization p=j:=by
    rw [hnc,Nat.factorization_mul (pow_pos (hp p hpP).1.pos _).ne' hc0.ne',Finsupp.add_apply,Nat.Prime.factorization_pow (hp p hpP).1,
      Nat.factorization_eq_zero_of_not_dvd ((hp p hpP).1.coprime_iff_not_dvd.mp hcop.symm)]
    simp
  have hnH:n∉H:=exact_layer_not_high P h I n p j (fun q hq=>⟨(hp q hq).1,(hp q hq).2.1⟩) hn0 ⟨hpP,hj,hv,hnq⟩ hjh
  exact ⟨by omega,by omega,Finset.mem_sdiff.mpr ⟨hsubR hn,hnH⟩,hnF1,hnF2,hnq,c,hnc,hmod⟩
#print axioms preallocated_actual_digit_pool
end Erdos287
