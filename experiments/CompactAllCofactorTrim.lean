import CompactAllCofactorSlots
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- All pairs of tracked odd prime rows can simultaneously avoid
adjacent top carriers when enough distinct endpoints are available
in a bounded exponent block. -/
theorem finite_multi_trim_contact_avoid_all_cofactor (I:Finset ℕ) (m X Y K:ℕ) (E R:ℕ→ℕ) (a:ℕ→ℕ→ℕ)
    (hP:∀ p∈I,p.Prime)
    (hY:2*K*Y<X*X) (hK:∀ p∈I,p^R p≤K)
    (hL:∀ p∈I,∀i<m,X≤p^(E p+a p i))
    (hU:∀ p∈I,∀i<m,p^(E p+a p i)≤Y)
    (hjump:∀ p∈I,∀ i<m,∀ j<m,i<j→K<p^(a p j-a p i)∧a p i<a p j)
    (hm:(I.product I).card<m):
    ∃ i<m,∀ p∈I,∀ q∈I,p≠q→∀ k∈Finset.Icc 1 (p^R p-1),∀ l∈Finset.Icc 1 (q^R q-1),
      (k:ℤ)*p^(E p+a p i)-(l:ℤ)*q^(E q+a q i)≠1 ∧
      (k:ℤ)*p^(E p+a p i)-(l:ℤ)*q^(E q+a q i)≠ -1 := by
  classical
  let J:=(I.product I).filter (fun t=>t.1≠t.2)
  have hx:∀ t∈J,∃ C:Finset ℕ,C.card≤1 ∧ ∀ i<m,
      (∃ k∈Finset.Icc 1 (t.1^R t.1-1),∃ l∈Finset.Icc 1 (t.2^R t.2-1),
       (k:ℤ)*t.1^(E t.1+a t.1 i)-(l:ℤ)*t.2^(E t.2+a t.2 i)=1∨
       (k:ℤ)*t.1^(E t.1+a t.1 i)-(l:ℤ)*t.2^(E t.2+a t.2 i)= -1)→i∈C:=by
    intro t ht
    obtain ⟨ht,hn⟩:=Finset.mem_filter.mp ht
    obtain ⟨hp,hq⟩:=Finset.mem_product.mp ht
    exact multi_rows_contact_card_all_cofactor t.1 t.2 m (E t.1) (E t.2) (R t.1) (R t.2) X Y K (hP t.1 hp) (hP t.2 hq) hY (hK t.1 hp) (a t.1) (a t.2) (hjump t.1 hp) (hL t.1 hp) (hU t.1 hp) (hL t.2 hq)
  let bad:ℕ×ℕ→Finset ℕ:=fun t=>if h:t∈J then Classical.choose (hx t h) else ∅
  have hb:∀ t (ht:t∈J),bad t=Classical.choose (hx t ht):=by intro t ht;simp [bad,ht]
  have hcard:(J.biUnion bad).card<m:=by
    have hle:(J.biUnion bad).card≤∑ t∈J,1:=by
      apply Finset.card_biUnion_le.trans
      apply Finset.sum_le_sum
      intro t ht
      rw [hb t ht]
      exact (Classical.choose_spec (hx t ht)).1
    have hcardJ:J.card≤(I.product I).card:=Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.sum_const,smul_eq_mul,mul_one] at hle
    exact hle.trans_lt (hcardJ.trans_lt hm)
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
#print axioms finite_multi_trim_contact_avoid_all_cofactor
end Erdos287.FreeLayerLift
