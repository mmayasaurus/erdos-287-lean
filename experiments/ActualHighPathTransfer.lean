import ActualGroupedSupport
import ActualRowClassBudget
open scoped BigOperators
namespace Erdos287

/-- The abstract path construction applies to the actual joint
high-prime-power test, with only the local block classification
and budgets remaining as hypotheses. -/
theorem actual_high_path_transfer (A B E:Finset ℕ) (a M Q:ℕ)
    (R:Finset ℕ) (e k:ℕ→ℕ) (P:Option ℕ→Finset (Finset ℕ))
    (z:ℚ)
    (hR:∀ p∈R,p.Prime ∧ 0<k p ∧ k p≤e p ∧
      (Nat.lcmUpto M).factorization p=e p ∧ M<(p^(e p-k p+1))*(p^(e p-k p+1)))
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAI:A⊆Finset.Icc a M) (hBI:B⊆Finset.Icc a M)
    (ha:0<a) (hQ:0<Q)
    (hc:∀ i∈insert none (R.image some),(P i).biUnion id=highSupportSites A B M R k i)
    (hp:∀ i∈insert none (R.image some),(↑(P i):Set (Finset ℕ)).PairwiseDisjoint id)
    (hz:∀ i∈insert none (R.image some),∀ H∈P i,
      signedDelta A B (fun n=>highSupportWeight M R k n i) H=0)
    (hE:Q*E.card≤4*M)
    (hmix:∀ i∈insert none (R.image some),∀ H∈P i,
      (∃ n∈A\B,n∈H)→(∃ n∈B\A,n∈H)→H⊆E)
    (hclass:∀ i∈insert none (R.image some),∀ H∈P i,
      H⊆E ∨ ∃ s:ℕ,H.card≤s+1 ∧ Q*s≤M)
    (hlo:∑ n∈A,(1:ℚ)/n≤z) (hhi:z≤∑ n∈B,(1:ℚ)/n) :
    ∃ S⊆Finset.Icc a M,gapSafe S a M ∧
      (∀ p∈R,(∑ n∈S,Nat.lcmUpto M/n)≡(∑ n∈A,Nat.lcmUpto M/n) [MOD p^(k p)]) ∧
      |(∑ n∈S,(1:ℚ)/n)-z|≤((4*M+Q:ℕ):ℚ)/(Q*a) := by
  classical
  have hAP : ∀ n∈A,0<n ∧ n≤M := fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hAI hn)).1,(Finset.mem_Icc.mp (hAI hn)).2⟩
  have hBP : ∀ n∈B,0<n ∧ n≤M := fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hBI hn)).1,(Finset.mem_Icc.mp (hBI hn)).2⟩
  obtain ⟨hcover,hd⟩ := high_support_partition A B M R e k hR hAP hBP
  change ((insert none (R.image some)).biUnion (highSupportSites A B M R k)=(A\B)∪(B\A)) at hcover
  change (↑(insert none (R.image some)):Set (Option ℕ)).PairwiseDisjoint (highSupportSites A B M R k) at hd
  obtain ⟨S,hS,hgap,hpass,herr⟩ := grouped_path_interpolation
    (fun i=>ZMod (highSupportMod R k i)) A B E a M Q
    (insert none (R.image some)) (highSupportSites A B M R k) P
    (highSupportWeight M R k) (∑ n∈A,highSupportWeight M R k n) z
    hA hB hAI hBI ha hQ hcover hd hc hp rfl
    (high_support_weight_off A B M R e k hR hAP hBP) hz hE hmix hclass hlo hhi
  refine ⟨S,hS,hgap,?_,herr⟩
  intro p hp
  have hh : (∑ n∈S,highSupportWeight M R k n (some p))=
      ∑ n∈A,highSupportWeight M R k n (some p) := by
    rw [←Finset.sum_apply,←Finset.sum_apply]
    exact congrFun hpass (some p)
  unfold highSupportWeight at hh
  rw [←Nat.cast_sum,←Nat.cast_sum] at hh
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mp hh
  simpa [highSupportMod,hp] using he
#print axioms actual_high_path_transfer
end Erdos287
