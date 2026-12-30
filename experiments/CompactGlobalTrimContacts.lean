import CompactGlobalContactSlots
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- All pairs of tracked odd prime rows can simultaneously avoid
adjacent top carriers when enough distinct endpoints are available
in a bounded exponent block. -/
theorem finite_multi_trim_contact_avoid_global (I:Finset ℕ) (m U:ℕ) (E R:ℕ→ℕ) (a:ℕ→ℕ→ℕ)
    (hP:∀ p∈I,p.Prime)
    (global:∀ p∈I,∀q∈I,p≠q→∀ k l:ℕ,0<k→0<l→∀ c:ℤ,c=1∨c= -1→
      ∀ V:Finset (ℕ×ℕ),(∀ t∈V,(k:ℤ)*p^t.1-(l:ℤ)*q^t.2=c)→V.card≤U)
    (hinj:∀ p∈I,Set.InjOn (a p) (↑(Finset.range m):Set ℕ))
    (hm:∑ t∈I.product I,2*(t.1^R t.1-1)*(t.2^R t.2-1)*U<m):
    ∃ i<m,∀ p∈I,∀ q∈I,p≠q→∀ k∈Finset.Icc 1 (p^R p-1),∀ l∈Finset.Icc 1 (q^R q-1),
      (k:ℤ)*p^(E p+a p i)-(l:ℤ)*q^(E q+a q i)≠1 ∧
      (k:ℤ)*p^(E p+a p i)-(l:ℤ)*q^(E q+a q i)≠ -1 := by
  classical
  let J:=(I.product I).filter (fun t=>t.1≠t.2)
  have hx:∀ t∈J,∃ C:Finset ℕ,C.card≤2*(t.1^R t.1-1)*(t.2^R t.2-1)*U ∧ ∀ i<m,
      (∃ k∈Finset.Icc 1 (t.1^R t.1-1),∃ l∈Finset.Icc 1 (t.2^R t.2-1),
       (k:ℤ)*t.1^(E t.1+a t.1 i)-(l:ℤ)*t.2^(E t.2+a t.2 i)=1∨
       (k:ℤ)*t.1^(E t.1+a t.1 i)-(l:ℤ)*t.2^(E t.2+a t.2 i)= -1)→i∈C:=by
    intro t ht
    obtain ⟨ht,hn⟩:=Finset.mem_filter.mp ht
    obtain ⟨hp,hq⟩:=Finset.mem_product.mp ht
    exact multi_rows_contact_card_from_global t.1 t.2 m (E t.1) (E t.2) (R t.1) (R t.2) U (hP t.1 hp) (hP t.2 hq) hn (global t.1 hp t.2 hq hn) (a t.1) (a t.2) (hinj t.1 hp)
  let bad:ℕ×ℕ→Finset ℕ:=fun t=>if h:t∈J then Classical.choose (hx t h) else ∅
  have hb:∀ t (ht:t∈J),bad t=Classical.choose (hx t ht):=by intro t ht;simp [bad,ht]
  have hcard:(J.biUnion bad).card<m:=by
    have hle:(J.biUnion bad).card≤∑ t∈J,2*(t.1^R t.1-1)*(t.2^R t.2-1)*U:=by
      apply Finset.card_biUnion_le.trans
      apply Finset.sum_le_sum
      intro t ht
      rw [hb t ht]
      exact (Classical.choose_spec (hx t ht)).1
    exact hle.trans_lt ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_lt hm)
  have hnot:¬Finset.range m⊆J.biUnion bad:=by
    intro h
    have :=Finset.card_le_card h
    rw [Finset.card_range] at this
    omega
  obtain ⟨i,hi,hni⟩:=Finset.not_subset.mp hnot
  refine ⟨i,Finset.mem_range.mp hi,?_⟩
  intro p hp q hq hn k hk l hl
  have ht:(p,q)∈J:=Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hn⟩
  have hc:= (Classical.choose_spec (hx (p,q) ht)).2 i (Finset.mem_range.mp hi)
  constructor <;> intro hh <;> apply hni <;> apply Finset.mem_biUnion.mpr <;> refine ⟨(p,q),ht,?_⟩ <;> rw [hb (p,q) ht]
  · exact hc ⟨k,hk,l,hl,Or.inl hh⟩
  · exact hc ⟨k,hk,l,hl,Or.inr hh⟩
#print axioms finite_multi_trim_contact_avoid_global
end Erdos287.FreeLayerLift
