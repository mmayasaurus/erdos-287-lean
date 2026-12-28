import SparseReservePairPacking
open scoped BigOperators
namespace Erdos287
/-- Among linearly many pairs with gap < K, one fixed gap
occurs linearly often. The starts of those pairs are distinct. -/
theorem equal_gap_pair_class (E:Finset (ℕ×ℕ)) (K:ℕ)
    (hK:0<K) (hE:∀ q∈E,q.1<q.2∧q.2-q.1<K)
    (hdis:(↑E:Set (ℕ×ℕ)).PairwiseDisjoint (fun q=>({q.1,q.2}:Finset ℕ)))
    (hne:E.Nonempty):
    ∃ d:ℕ,0<d∧d<K∧∃ T:Finset ℕ,K*T.card≥E.card∧
      (∀ x∈T,(x,x+d)∈E) := by
  classical
  let D:=E.image (fun q=>q.2-q.1)
  let C:=fun d=>E.filter (fun q=>q.2-q.1=d)
  have hD:D.Nonempty:=hne.image _
  obtain ⟨d,hd,hmax⟩:=Finset.exists_max_image D (fun d=>(C d).card) hD
  obtain ⟨q,hq,he⟩:=Finset.mem_image.mp hd
  have hdp:0<d:=by have :=(hE q hq).1;omega
  have hdK:d<K:=he ▸ (hE q hq).2
  let T:=(C d).image Prod.fst
  have hinj:Set.InjOn Prod.fst (↑(C d):Set (ℕ×ℕ)):=by
    intro x hx y hy heq
    by_contra hne
    apply (Finset.disjoint_left.mp (hdis (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hne)) (a:=x.1)
    · simp
    · simp [heq]
  have hcard:T.card=(C d).card:=Finset.card_image_of_injOn hinj
  have hDcard:D.card≤K:=by
    have hsub:D⊆Finset.range K:=by
      intro v hv
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (hE q hq).2
    simpa using Finset.card_le_card hsub
  have hsum:E.card≤K*(C d).card:=by
    rw [Finset.card_eq_sum_card_image (fun q=>q.2-q.1) E]
    have hh:=Finset.sum_le_sum (fun v hv=>hmax v hv)
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hDcard)
  refine ⟨d,hdp,hdK,T,by rw [hcard];exact hsum,?_⟩
  intro x hx
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
  have hh:=Finset.mem_filter.mp hq
  have hEq:q.1+d=q.2:=by have :=(hE q hh.1).1;omega
  rw [hEq]
  exact hh.1
#print axioms equal_gap_pair_class
end Erdos287
