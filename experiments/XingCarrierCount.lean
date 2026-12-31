import XingCarrierFrequency
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Counting form of the missing-row argument, allowing one shared deletion set. -/
theorem xing_carrier_count
    (A S D P:Finset ℕ) (C:ℕ→ℕ→Finset ℕ)
    (Q K R H:ℕ) (h:ℤ)
    (hm:∀ a∈A,0<a ∧ (a:ℤ)<2*h ∧ 2*h+(a:ℤ)<2*(Q:ℤ))
    (hcover:∀ v:ℕ,(∀ q∈P,q∣v)→Q∣v)
    (hC:∀ a∈A,∀ q∈P,C a q⊆S)
    (hK:∀ a∈A,∀ q∈P,K≤(C a q).card)
    (hcar:∀ a∈A,∀ q∈P,∀ n∈C a q,0<n∧a∣n∧q∣n∧n≤a*H)
    (hR:∀ n∈S,(A.filter fun a=>a∣n).card≤R):
    A.card*K≤R*(D.card+(S.filter fun n=>n∉D ∧ n≤2*H*(xingDist h n).toNat).card) := by
  classical
  have hx:∀ a:ℕ,a∈A→∃ q∈P,¬(q:ℤ)∣(a:ℤ)*xingNearest h a:=by
    intro a ha
    exact xing_missing_power_choice P Q h a (hm a ha).1 (hm a ha).2.1 (hm a ha).2.2 hcover
  let chosen:ℕ→ℕ:=fun a=>if ha:a∈A then Classical.choose (hx a ha) else 0
  have hc:∀ a∈A,chosen a∈P∧¬(chosen a:ℤ)∣(a:ℤ)*xingNearest h a:=by
    intro a ha
    simpa only [chosen,dif_pos ha] using Classical.choose_spec (hx a ha)
  let T:=S.filter fun n=>n∉D ∧ n≤2*H*(xingDist h n).toNat
  have hsub:∀ a∈A,C a (chosen a)⊆D∪T:=by
    intro a ha n hn
    by_cases hd:n∈D
    · exact Finset.mem_union_left _ hd
    · obtain ⟨hnpos,han,hqn,hnle⟩:=hcar a ha _ (hc a ha).1 n hn
      obtain ⟨d,hdn⟩:=han
      have hdpos:0<d:=by
        by_contra! hh
        have hz:d=0:=by omega
        rw [hdn,hz,mul_zero] at hnpos
        omega
      have ha':0<(a:ℤ):=by exact_mod_cast (hm a ha).1
      have hd':0<(d:ℤ):=by exact_mod_cast hdpos
      have hqn':(chosen a:ℤ)∣(a:ℤ)*(d:ℤ):=by exact_mod_cast (show chosen a∣a*d by rwa [←hdn])
      have Hn:=xing_missing_distance h a d (chosen a) ha' hd' hqn' (hc a ha).2
      have hn':(n:ℤ)=(a:ℤ)*(d:ℤ):=by exact_mod_cast hdn
      rw [←hn'] at Hn
      have hae:a≤2*(xingDist h n).toNat:=by omega
      apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hC a ha _ (hc a ha).1 hn,hd,?_⟩
      calc
        n≤a*H:=hnle
        _≤(2*(xingDist h n).toNat)*H:=Nat.mul_le_mul_right H hae
        _=2*H*(xingDist h n).toNat:=by ring
  have hcon:=carrier_global_budget A (D∪T) C (fun _ _=>1) chosen
    (fun _=>K) (fun _=>R) hsub
    (by intro a ha; simpa using hK a ha _ (hc a ha).1)
    (by
      intro n hn
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      by_cases hh:n∈S
      · apply le_trans (Finset.card_le_card (show A.filter (fun a=>n∈C a (chosen a))⊆A.filter (fun a=>a∣n) from by
          intro a ha
          obtain ⟨haA,hnC⟩:=Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨haA,(hcar a haA _ (hc a haA).1 n hnC).2.1⟩))
        exact hR n hh
      · have he:A.filter (fun a=>n∈C a (chosen a))=∅:=by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro a ha
          obtain ⟨haA,hnC⟩:=Finset.mem_filter.mp ha
          exact hh (hC a haA _ (hc a haA).1 hnC)
        simp [he])
  simp only [Finset.sum_const,nsmul_eq_mul] at hcon
  calc
    _≤(D∪T).card*R:=hcon
    _≤(D.card+T.card)*R:=Nat.mul_le_mul_right R (Finset.card_union_le _ _)
    _=R*(D.card+T.card):=Nat.mul_comm _ _

#print axioms xing_carrier_count
end Erdos287
