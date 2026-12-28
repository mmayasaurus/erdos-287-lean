import SparseReservePairPacking
open scoped BigOperators
namespace Erdos287
/-- A dense safe reserve provides a small positive proportion of
disjoint pairs in a fixed distance window, while leaving a large
coarse reserve. The required distance grows as the inverse of
the chosen pair fraction. -/
theorem sparse_reserve_fine_supply (S:Finset ℕ) (M D r:ℕ)
    (hD:0<D) (hr:0<r) (hM:16*D*r≤M)
    (hS:∀ d∈S,d≤M)(hdense:D*S.card≥M):
    ∃ E:Finset (ℕ×ℕ),
      (∀ z∈E,z.1∈S∧z.2∈S∧z.1+r≤z.2∧z.2-z.1<16*D*r) ∧
      (↑E:Set (ℕ×ℕ)).PairwiseDisjoint (fun z=>({z.1,z.2}:Finset ℕ)) ∧
      E.card=M/(8*D) ∧
      (S\pairVertices E).card≥M/(2*D) := by
  obtain ⟨E,hE,hdis,hc⟩:=sparse_reserve_pair_packing S M (16*D*r) r (by positivity) hr hS
  have h1:16*D*r*(M/(16*D*r))≤M:=by simpa [mul_comm] using Nat.div_mul_le_self M (16*D*r)
  have h2:16*D*r*(M/(16*D*r)+1)≤2*M:=by nlinarith only [h1,hM]
  have h3:8*D*(r*(M/(16*D*r)+1))≤M:=by nlinarith only [h2]
  have h4:8*D*(2*E.card+r*(M/(16*D*r)+1))≥8*M:=by
    have hh:=Nat.mul_le_mul_left (8*D) hc
    nlinarith only [hh,hdense]
  have hsize:M/(8*D)≤E.card:=by
    have hh:16*D*E.card≥7*M:=by nlinarith only [h3,h4]
    have hq:=Nat.div_mul_le_self M (8*D)
    by_contra! h
    have hh':(8*D)*E.card<(8*D)*(M/(8*D)):=Nat.mul_lt_mul_of_pos_left h (by positivity)
    nlinarith only [hh,hq,hh']
  obtain ⟨J,hJ,hJc⟩:=Finset.exists_subset_card_eq hsize
  have hV:(pairVertices J).card≤2*J.card:=by
    have h:(pairVertices J).card≤∑ q∈J,({q.1,q.2}:Finset ℕ).card:=Finset.card_biUnion_le
    exact h.trans ((Finset.sum_le_sum (fun q hq=>(Finset.card_insert_le _ _).trans (by simp:({q.2}:Finset ℕ).card+1≤2))).trans (by simp [Nat.mul_comm]))
  have hpart:S.card=(S\pairVertices J).card+(S∩pairVertices J).card:=(Finset.card_sdiff_add_card_inter _ _).symm
  have hI:(S∩pairVertices J).card≤(pairVertices J).card:=Finset.card_le_card Finset.inter_subset_right
  have hcoarse:M/(2*D)≤(S\pairVertices J).card:=by
    have hh:=Nat.div_mul_le_self M (8*D)
    have hq:=Nat.div_mul_le_self M (2*D)
    have h1:D*S.card≤D*((S\pairVertices J).card+2*J.card):=by
      apply Nat.mul_le_mul_left D
      omega
    have h2:4*D*(S\pairVertices J).card≥3*M:=by
      rw [hJc] at h1
      nlinarith only [h1,hh,hdense]
    by_contra! h
    have hh':(2*D)*(S\pairVertices J).card<(2*D)*(M/(2*D)):=Nat.mul_lt_mul_of_pos_left h (by positivity)
    nlinarith only [h2,hq,hh']
  exact ⟨J,fun z hz=>hE z (hJ hz),fun x hx y hy hne=>hdis (hJ hx) (hJ hy) hne,hJc,hcoarse⟩
#print axioms sparse_reserve_fine_supply
end Erdos287
