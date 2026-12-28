import SecondOrderPairSupplyDistinct
import SparseReserveCubicMass
open scoped BigOperators
namespace Erdos287
theorem small_second_order_fraction (S:Finset ℕ) (M D r R F:ℕ)
    (hD:0<D) (hr:0<r) (hR:0<R)
    (hM:16*D*r≤M) (hM2:16*(16*D*r)*(16*D)*R≤M)
    (hF:8*((16*D*r)*(16*D))≤F) (hF':8*D≤F)
    (hS:∀ d∈S,d≤M) (hdense:D*S.card≥M):
    ∃ d:ℕ,0<d∧d<16*D*r∧
    ∃ G:Finset (ℕ×ℕ),
      (∀ q∈G,q.1∈S∧q.1+d∈S∧q.2∈S∧q.2+d∈S∧q.1+R≤q.2∧q.2-q.1<16*(16*D*r)*(16*D)*R)∧
      (∀ q∈G,q.1+d≠q.2∧q.1≠q.2+d)∧
      (↑G:Set (ℕ×ℕ)).PairwiseDisjoint (fun q=>({q.1,q.1+d,q.2,q.2+d}:Finset ℕ))∧
      G.card=M/F ∧ 2*D*(S\secondVertices G d).card≥M := by
  obtain ⟨d,hd,hdK,G,hG,hneq,hdis,hcard⟩:=second_order_pair_supply_distinct S M D r R hD hr hR hM hM2 hS hdense
  have hF0:0<F:=(show 0<8*D by positivity).trans_le hF'
  have hcount:M/F≤G.card:=by rw [hcard];exact Nat.div_le_div_left hF (by positivity)
  obtain ⟨J,hJ,hJc⟩:=Finset.exists_subset_card_eq hcount
  have hv:(secondVertices J d).card≤4*J.card:=by
    unfold secondVertices
    apply (Finset.card_biUnion_le).trans
    simpa [mul_comm] using Finset.sum_le_sum (s:=J) (f:=fun q:ℕ×ℕ=>({q.1,q.1+d,q.2,q.2+d}:Finset ℕ).card) (g:=fun _=>4) (fun q hq=>by
      calc
        _ ≤ ({q.1+d,q.2,q.2+d}:Finset ℕ).card+1 := Finset.card_insert_le _ _
        _ ≤ (({q.2,q.2+d}:Finset ℕ).card+1)+1 := by gcongr;exact Finset.card_insert_le _ _
        _ ≤ 4 := by have hh:=Finset.card_insert_le q.2 ({q.2+d}:Finset ℕ);simp at hh;omega)
  have hfloor:F*J.card≤M:=by rw [hJc];exact Nat.mul_div_le M F
  have hbudget:8*D*J.card≤M:=(Nat.mul_le_mul_right _ hF').trans hfloor
  have hle:S.card≤(S\secondVertices J d).card+(secondVertices J d).card:=by
    have he:S⊆(S\secondVertices J d)∪secondVertices J d:=by
      intro x hx;by_cases h:x∈secondVertices J d
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
    exact (Finset.card_le_card he).trans (Finset.card_union_le _ _)
  refine ⟨d,hd,hdK,J,fun q hq=>hG q (hJ hq),fun q hq=>hneq q (hJ hq),fun x hx y hy hne=>hdis (hJ hx) (hJ hy) hne,hJc,?_⟩
  have h1:=Nat.mul_le_mul_left D hle
  have h2:=Nat.mul_le_mul_left (2*D) hv
  nlinarith only [h1,h2,hbudget,hdense]
#print axioms small_second_order_fraction
end Erdos287
