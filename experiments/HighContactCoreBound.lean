import JointSievedSeparatedHigh
open scoped BigOperators
namespace Erdos287

/-- For a fixed high row, each other row supplies at most two
adjacent contacts when the product of the powers exceeds M.
Thus the geometric core of high support is at most quadratic
in the number of watched primes. -/
theorem high_contact_core_bound (P:Finset ℕ) (Q:ℕ→ℕ) (M:ℕ)
    (hq:∀ p∈P,1<Q p)
    (hc:∀ p∈P,∀ q∈P,p≠q→(Q p).Coprime (Q q) ∧ M<Q p*Q q) :
    let H:=highCarrierSupport (Finset.Icc 1 M) P Q
    (H.filter (fun n=>n-1∈H ∨ n+1∈H)).card≤2*P.card*(P.card-1) := by
  classical
  dsimp only
  let I:=Finset.Icc 1 M
  let H:=highCarrierSupport I P Q
  let R:=fun p=>H.filter (fun n=>Q p∣n ∧ (n-1∈H ∨ n+1∈H))
  have hsub:H.filter (fun n=>n-1∈H ∨ n+1∈H)⊆P.biUnion R:=by
    intro n hn
    obtain ⟨hnH,hnAdj⟩:=Finset.mem_filter.mp hn
    obtain ⟨p,hp,hpn⟩:=Finset.mem_biUnion.mp hnH
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hnH,(Finset.mem_filter.mp hpn).2,hnAdj⟩⟩
  calc
    (H.filter (fun n=>n-1∈H ∨ n+1∈H)).card≤(P.biUnion R).card:=Finset.card_le_card hsub
    _≤∑ p∈P,(R p).card:=Finset.card_biUnion_le
    _≤∑ p∈P,2*(P.card-1):=by
      apply Finset.sum_le_sum
      intro p hp
      have hR:∀ n∈R p,0<n ∧ n≤M ∧ Q p∣n:=by
        intro n hn
        obtain ⟨hnH,hdiv,_⟩:=Finset.mem_filter.mp hn
        obtain ⟨q,hq',hqI⟩:=Finset.mem_biUnion.mp hnH
        obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp (Finset.mem_filter.mp hqI).1
        exact ⟨by omega,hhi,hdiv⟩
      have hblock:∀ n∈R p,∃ q∈P.erase p,Q q∣n-1 ∨ Q q∣n+1:=by
        intro n hn
        have hnd:Q p∣n:=(hR n hn).2.2
        have hnp:0<n:=(hR n hn).1
        rcases (Finset.mem_filter.mp hn).2.2 with h|h
        · obtain ⟨q,hqP,hqI⟩:=Finset.mem_biUnion.mp h
          have hqd:Q q∣n-1:=(Finset.mem_filter.mp hqI).2
          have hne:q≠p:=by
            intro he;subst q
            have hh:=Nat.dvd_sub hnd hqd
            rw [show n-(n-1)=1 by omega] at hh
            exact (not_le_of_gt (hq p hp)) (Nat.le_of_dvd (by decide) hh)
          exact ⟨q,Finset.mem_erase.mpr ⟨hne,hqP⟩,Or.inl hqd⟩
        · obtain ⟨q,hqP,hqI⟩:=Finset.mem_biUnion.mp h
          have hqd:Q q∣n+1:=(Finset.mem_filter.mp hqI).2
          have hne:q≠p:=by
            intro he;subst q
            have hh:=Nat.dvd_sub hqd hnd
            simp at hh
            exact (ne_of_gt (hq p hp)) hh
          exact ⟨q,Finset.mem_erase.mpr ⟨hne,hqP⟩,Or.inr hqd⟩
      have hh:=joint_high_contact_budget (R p) (P.erase p) Q (Q p) M (by have :=hq p hp;omega)
        (fun q hq'=>⟨by have :=hq q (Finset.mem_erase.mp hq').2;omega,(hc p hp q (Finset.mem_erase.mp hq').2 (Finset.mem_erase.mp hq').1.symm).1⟩) hR hblock
      have hs:(∑ q∈P.erase p,2*(M/(Q p*Q q)+1))=2*(P.card-1):=by
        calc
          _=∑ q∈P.erase p,(2:ℕ):=by
            apply Finset.sum_congr rfl
            intro q hq'
            rw [Nat.div_eq_of_lt (hc p hp q (Finset.mem_erase.mp hq').2 (Finset.mem_erase.mp hq').1.symm).2]
          _=_:=by simp [Finset.card_erase_of_mem hp,Nat.mul_comm]
      rwa [hs] at hh
    _=_:=by simp [Nat.mul_left_comm,Nat.mul_comm]
#print axioms high_contact_core_bound
end Erdos287
