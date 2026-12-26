import HighRowSmallCutoff
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- Exact reduced high-row test using only the geometric core
and top layers. The total size bound is polynomial in the prime
set size and maximum watched prime, independently of K. -/
theorem high_small_core_theorem (P:Finset ℕ) (h:ℕ→ℕ) (a M K:ℕ)
    (ha:0<a) (hwide:2*a<M) (hM:K*K<M)
    (hp:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M ∧ M≤K*p^h p) :
    let I:=Finset.Icc a M
    let Q:=fun p=>p^h p
    let H:=highCarrierSupport I P Q
    ∃ C⊆H,∃ t:ℕ→ℕ,
      let T:=C∪P.biUnion (fun p=>(highRow I Q p).filter (fun n=>p^t p∣n))
      T.card≤(2*P.card*(P.card-1)+2)+∑ p∈P,4*(p+2*P.card+1) ∧
      ((∃ S⊆H,a∉H\S ∧ M∉H\S ∧ separatedHoles (H\S) ∧
        ∀ p∈P,p^(Nat.log p M+1-h p)∣∑ n∈S,Nat.lcmUpto M/n) ↔
       (∃ U⊆C,(a∈H→a∈U) ∧ (M∈H→M∈U) ∧
         (∀ n∈C,n+1∈C→n∈U ∨ n+1∈U) ∧
         ∀ p∈P,∃ V⊆(highRow I Q p).filter (fun n=>p^t p∣n)\C,
           p^(Nat.log p M+1-t p)∣∑ n∈(U∩highRow I Q p)∪V,Nat.lcmUpto M/n)) := by
  classical
  dsimp only
  let I:=Finset.Icc a M
  let Q:=fun p=>p^h p
  let H:=highCarrierSupport I P Q
  let C0:=H.filter (fun n=>n-1∈H ∨ n+1∈H)
  let C:=C0∪(H∩{a,M})
  have hCH:C⊆H:=Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_left
  have hq:∀ p∈P,1<Q p:=by
    intro p hp'
    have hh:=hp p hp'
    have ht:p^1≤p^h p:=Nat.pow_le_pow_right hh.1.pos hh.2.1
    simpa using hh.1.one_lt.trans_le (by simpa using ht)
  have hc:∀ p∈P,∀ q∈P,p≠q→(Q p).Coprime (Q q) ∧ M<Q p*Q q:=by
    intro p hp' q hq' hne
    refine ⟨((Nat.coprime_primes (hp p hp').1 (hp q hq').1).mpr hne).pow_left _ |>.pow_right _,?_⟩
    have h1:=Nat.mul_le_mul (hp p hp').2.2.2 (hp q hq').2.2.2
    by_contra! hbad
    have h2:=Nat.mul_le_mul_right (K*K) hbad
    have h3:=Nat.mul_lt_mul_of_pos_right hM (show 0<M by omega)
    dsimp [Q] at h2
    nlinarith
  have hHH:H⊆highCarrierSupport (Finset.Icc 1 M) P Q:=by
    intro n hn
    obtain ⟨p,hp',hnp⟩:=Finset.mem_biUnion.mp hn
    obtain ⟨hnI,hnd⟩:=Finset.mem_filter.mp hnp
    have hh:=Finset.mem_Icc.mp hnI
    exact Finset.mem_biUnion.mpr ⟨p,hp',Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hh.2⟩,hnd⟩⟩
  have hC0:C0.card≤2*P.card*(P.card-1):=by
    apply (Finset.card_le_card (show C0⊆(highCarrierSupport (Finset.Icc 1 M) P Q).filter (fun n=>n-1∈highCarrierSupport (Finset.Icc 1 M) P Q ∨ n+1∈highCarrierSupport (Finset.Icc 1 M) P Q) from ?_)).trans (high_contact_core_bound P Q M hq hc)
    intro n hn
    obtain ⟨hnH,hadj⟩:=Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hHH hnH,hadj.imp (fun hn=>hHH hn) (fun hn=>hHH hn)⟩
  have hCb:C.card≤2*P.card*(P.card-1)+2:=(Finset.card_union_le _ _).trans (Nat.add_le_add hC0
    ((Finset.card_le_card Finset.inter_subset_right).trans ((Finset.card_insert_le a ({M}:Finset ℕ)).trans (by simp))))
  have hex:∀ p:ℕ,∃ t:ℕ,p∈P→h p≤t ∧ t≤Nat.log p M+1 ∧
      M≤(4*(p+2*P.card+1))*p^t ∧
      ∀ j,h p≤j→j<t→a+p^j*(2*(p+2*P.card)+1)<M:=by
    intro p
    by_cases hp':p∈P
    · obtain ⟨t,ht⟩:=high_row_small_cutoff a M p (h p) (2*P.card) (hp p hp').1 (hp p hp').2.1 (by have hh:=hp p hp';omega) (by omega) hwide
      exact ⟨t,fun _=>ht⟩
    · exact ⟨0,fun h=>False.elim (hp' h)⟩
  choose t ht using hex
  have hE:∀ n∈H,n=a ∨ n=M→n∈C:=by
    intro n hn he
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hn,by rcases he with rfl|rfl <;> simp⟩)
  have hContact:∀ n∈H,n+1∈H→n∈C ∧ n+1∈C:=by
    intro n hn hn'
    refine ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,Or.inr hn'⟩),Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn',Or.inl ?_⟩)⟩
    simpa using hn
  refine ⟨C,hCH,t,?_,?_⟩
  · exact (high_core_small_top_budget P C h t (fun p=>4*(p+2*P.card+1)) a M ha
      (fun p hp'=>⟨(hp p hp').1,(ht p hp').2.2.1⟩)).trans (Nat.add_le_add_right hCb _)
  · apply high_core_actual_row_iff P C h t a M K ha hM
      (fun p hp'=>⟨(hp p hp').1,(hp p hp').2.1,(ht p hp').1,(ht p hp').2.1,(hp p hp').2.2.2⟩) hCH hE hContact
    intro p hp' j hj hjt
    -- individual contact core count is bounded independently per row
    have hr:(C∩highRow I Q p).card≤2*P.card:=by
      let R:=C0∩highRow I Q p
      have hR:∀ n∈R,0<n ∧ n≤M ∧ Q p∣n:=by
        intro n hn
        have hnP: n∈highRow I Q p:=(Finset.mem_inter.mp hn).2
        obtain ⟨hnI,hnd⟩:=Finset.mem_filter.mp hnP
        have hh:=Finset.mem_Icc.mp hnI
        exact ⟨ha.trans_le hh.1,hh.2,hnd⟩
      have hblock:∀ n∈R,∃ q∈P.erase p,Q q∣n-1 ∨ Q q∣n+1:=by
        intro n hn
        have hnd:Q p∣n:=(hR n hn).2.2
        have hnp:0<n:=(hR n hn).1
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hn).1).2 with hl|hu
        · obtain ⟨q,hqP,hqI⟩:=Finset.mem_biUnion.mp hl
          have hqd:Q q∣n-1:=(Finset.mem_filter.mp hqI).2
          have hne:q≠p:=by
            intro he;subst q
            have hd:=Nat.dvd_sub hnd hqd
            rw [show n-(n-1)=1 by omega] at hd
            exact (not_le_of_gt (hq p hp')) (Nat.le_of_dvd (by decide) hd)
          exact ⟨q,Finset.mem_erase.mpr ⟨hne,hqP⟩,Or.inl hqd⟩
        · obtain ⟨q,hqP,hqI⟩:=Finset.mem_biUnion.mp hu
          have hqd:Q q∣n+1:=(Finset.mem_filter.mp hqI).2
          have hne:q≠p:=by
            intro he;subst q
            have hd:=Nat.dvd_sub hqd hnd
            simp at hd
            exact (ne_of_gt (hq p hp')) hd
          exact ⟨q,Finset.mem_erase.mpr ⟨hne,hqP⟩,Or.inr hqd⟩
      have hrc:=joint_high_contact_budget R (P.erase p) Q (Q p) M (by have hh:=hq p hp';omega)
        (fun q hq'=>⟨by have hh:=hq q (Finset.mem_erase.mp hq').2;omega,(hc p hp' q (Finset.mem_erase.mp hq').2 (Finset.mem_erase.mp hq').1.symm).1⟩) hR hblock
      have hs:(∑ q∈P.erase p,2*(M/(Q p*Q q)+1))=2*(P.card-1):=by
        calc
          _=∑ q∈P.erase p,(2:ℕ):=by apply Finset.sum_congr rfl;intro q hq';rw [Nat.div_eq_of_lt (hc p hp' q (Finset.mem_erase.mp hq').2 (Finset.mem_erase.mp hq').1.symm).2]
          _=_:=by simp [Finset.card_erase_of_mem hp',Nat.mul_comm]
      rw [hs] at hrc
      have hsubset:C∩highRow I Q p⊆R∪{a,M}:=by
        intro n hn
        obtain ⟨hnC,hnR⟩:=Finset.mem_inter.mp hn
        rcases Finset.mem_union.mp hnC with hl|hu
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hl,hnR⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mp hu).2
      have hh:=(Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)
      have h2:({a,M}:Finset ℕ).card≤2:=(Finset.card_insert_le a ({M}:Finset ℕ)).trans (by simp)
      have hr0:0<P.card:=Finset.card_pos.mpr ⟨p,hp'⟩
      omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hr p)) 1)) a).trans_lt ((ht p hp').2.2.2 j hj hjt)
#print axioms high_small_core_theorem
end Erdos287
