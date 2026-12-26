import SaturatedValuationDigit
open scoped BigOperators
namespace Erdos287

/-- Complete all digits from valuation t−1 down to h of one
high row, while retaining any pre-selected protected core.
The explicit free layers may be arbitrary finite sets. -/
theorem high_valuation_sweep (M p h t:ℕ) (J:ℕ→Finset ℕ)
    (hp:p.Prime) (hh:1≤h) (ht:h≤t) (hte:t≤Nat.log p M+1)
    (hJ:∀ j,h≤j→j<t→∀ n∈J j,0<n ∧ n≤M ∧ n.factorization p=j)
    (hc:∀ j,h≤j→j<t→p≤(J j).card+1)
    (N:ℕ) (hN:p^(Nat.log p M+1-t)∣N) :
    ∃ S⊆(Finset.Ico h t).biUnion J,
      p^(Nat.log p M+1-h)∣N+∑ n∈S,Nat.lcmUpto M/n := by
  classical
  induction t using Nat.strong_induction_on generalizing N with
  | ind t ih =>
    by_cases he:h=t
    · subst t
      exact ⟨∅,Finset.empty_subset _,by simpa using hN⟩
    · let j:=t-1
      have hj:h≤j:=by dsimp [j];omega
      have hjt:j<t:=by dsimp [j];omega
      have hje:j≤Nat.log p M:=by dsimp [j];omega
      have hpow:Nat.log p M+1-t=Nat.log p M-j:=by dsimp [j];omega
      rw [hpow] at hN
      obtain ⟨T,hT,hpass⟩:=saturated_valuation_digit M p j N (J j) hp (hh.trans hj) hje
        (hJ j hj hjt) (hc j hj hjt) hN
      have hnew:p^(Nat.log p M+1-j)∣N+∑ n∈T,Nat.lcmUpto M/n:=by
        rwa [show Nat.log p M+1-j=Nat.log p M-j+1 by omega]
      obtain ⟨S,hS,hSsum⟩:=ih j hjt hj (by omega)
        (fun k hkh hkj=>hJ k hkh (hkj.trans hjt)) (fun k hkh hkj=>hc k hkh (hkj.trans hjt)) _ hnew
      have hdis:Disjoint T S:=by
        apply Finset.disjoint_left.mpr
        intro n hnT hnS
        obtain ⟨k,hk,hkn⟩:=Finset.mem_biUnion.mp (hS hnS)
        obtain ⟨hkh,hkj⟩:=Finset.mem_Ico.mp hk
        have h1: n.factorization p=j:=(hJ j hj hjt n (hT hnT)).2.2
        have h2: n.factorization p=k:=(hJ k hkh (hkj.trans hjt) n hkn).2.2
        omega
      refine ⟨T∪S,?_,?_⟩
      · intro n hn
        rcases Finset.mem_union.mp hn with hn|hn
        · exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_Ico.mpr ⟨hj,hjt⟩,hT hn⟩
        · obtain ⟨k,hk,hkn⟩:=Finset.mem_biUnion.mp (hS hn)
          exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,(Finset.mem_Ico.mp hk).2.trans hjt⟩,hkn⟩
      · rw [Finset.sum_union hdis,←add_assoc]
        exact hSsum
#print axioms high_valuation_sweep
end Erdos287
