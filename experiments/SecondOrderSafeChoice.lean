import SecondOrderPairSupply
import SparseReserveMassControl
open scoped BigOperators
namespace Erdos287
/-- In each four-site block choose a crossed pair of omissions.
Switching to the other crossed pair has precisely the second
finite difference as its mass cost. Arbitrarily many independent
blocks may be switched simultaneously. -/
theorem second_order_safe_choice (A P:Finset ℕ) (G F:Finset (ℕ×ℕ)) (M B a d:ℕ)
    (hB:B≤M) (ha:0<a) (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M) (hpar:∀ x∈P,x%2=0)
    (hsmooth:∀ x∈P,boundedPrimePowers x B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈A,Nat.lcmUpto M/x)
    (hG:∀ q∈G,q.1∈safeEvenReserve P A a M∧q.1+d∈safeEvenReserve P A a M∧q.2∈safeEvenReserve P A a M∧q.2+d∈safeEvenReserve P A a M)
    (hneq:∀ q∈G,q.1+d≠q.2∧q.1≠q.2+d)
    (hdis:(↑G:Set (ℕ×ℕ)).PairwiseDisjoint (fun q=>({q.1,q.1+d,q.2,q.2+d}:Finset ℕ)))
    (hF:F⊆G):
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈S,Nat.lcmUpto M/x)∧
      (∑ x∈S,(1:ℚ)/x)=(∑ x∈A,(1:ℚ)/x)-
        (∑ q∈G,((1:ℚ)/(q.1+d:ℕ)+1/q.2))-
        ∑ q∈F,(((1:ℚ)/q.1-1/(q.1+d:ℕ))-(1/q.2-1/(q.2+d:ℕ))) := by
  classical
  let U:=fun q:ℕ×ℕ=>if q∈F then ({q.1,q.2+d}:Finset ℕ) else {q.1+d,q.2}
  let T:=G.biUnion U
  have hUS:∀ q∈G,U q⊆safeEvenReserve P A a M:=by
    intro q hq
    obtain ⟨h1,h2,h3,h4⟩:=hG q hq
    dsimp [U];split
    · exact Finset.insert_subset_iff.mpr ⟨h1,Finset.singleton_subset_iff.mpr h4⟩
    · exact Finset.insert_subset_iff.mpr ⟨h2,Finset.singleton_subset_iff.mpr h3⟩
  have hUV:∀ q∈G,U q⊆({q.1,q.1+d,q.2,q.2+d}:Finset ℕ):=by
    intro q hq x hx
    dsimp [U] at hx;split at hx <;> simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢ <;> tauto
  have hUd:(↑G:Set (ℕ×ℕ)).PairwiseDisjoint U:=by
    intro q hq r hr hne
    exact (hdis hq hr hne).mono (hUV q hq) (hUV r hr)
  have hT:T⊆safeEvenReserve P A a M:=by
    intro x hx
    obtain ⟨q,hq,hx⟩:=Finset.mem_biUnion.mp hx
    exact hUS q hq hx
  have hTA:T⊆A:=fun x hx=>(Finset.mem_filter.mp (hT hx)).2.2.2.1
  have hdel:=safe_even_reserve_delete P A T M B a hB ha hA hg hP hpar hsmooth hpass hT
  refine ⟨A\T,Finset.sdiff_subset,hdel.2.1,hdel.2.2,?_⟩
  have hsplit:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ)/d) hTA
  have hsum:∑ x∈T,(1:ℚ)/x=(∑ q∈G,((1:ℚ)/(q.1+d:ℕ)+1/q.2))+
        ∑ q∈F,(((1:ℚ)/q.1-1/(q.1+d:ℕ))-(1/q.2-1/(q.2+d:ℕ))) := by
    rw [Finset.sum_biUnion hUd]
    have he:∀ q∈G,(∑ x∈U q,(1:ℚ)/x)=((1:ℚ)/(q.1+d:ℕ)+1/q.2)+
      (if q∈F then ((1:ℚ)/q.1-1/(q.1+d:ℕ))-(1/q.2-1/(q.2+d:ℕ)) else 0):=by
      intro q hq
      dsimp [U];split
      · rw [Finset.sum_insert (by simpa using (hneq q hq).2)]
        simp;ring
      · rw [Finset.sum_insert (by simpa using (hneq q hq).1)]
        simp
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hF]
  linarith
#print axioms second_order_safe_choice
end Erdos287
