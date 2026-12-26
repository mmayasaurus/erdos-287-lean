import ProtectedBaselineMassTarget
open scoped BigOperators
namespace Erdos287

/-- Preallocate a fixed number of candidates per lower digit;
the entire reserve has a polynomial cardinality bound. -/
theorem preallocate_all_digits (P:Finset ℕ) (h:ℕ→ℕ) (B:ℕ)
    (good:ℕ→ℕ→ℕ→Finset ℕ)
    (hP:∀ p∈P,p≤B)
    (hgood:∀ p∈P,∀ (j:ℕ), (0 < j) → (j < h p) →∀ (r:ℕ), (0 < r) → (r < p) →
      2*(∑ p∈P,(h p-1))+1≤(good p j r).card) :
    ∃ Pool:ℕ→ℕ→ℕ→Finset ℕ,∃ R:Finset ℕ,
      R.card≤(2*(∑ p∈P,(h p-1))+1)*B*∑ p∈P,(h p-1) ∧
      ∀ p∈P,∀ (j:ℕ), (0 < j) → (j < h p) →∀ (r:ℕ), (0 < r) → (r < p) →
        (Pool p j r).card=2*(∑ p∈P,(h p-1))+1 ∧ Pool p j r⊆good p j r ∧ Pool p j r⊆R := by
  classical
  let D:=2*(∑ p∈P,(h p-1))+1
  have hex:∀ (p j r:ℕ),∃ S:Finset ℕ,p∈P→(0<j)→(j<h p)→(0<r)→(r<p)→S.card=D ∧ S⊆good p j r:=by
    intro p j r
    by_cases hc:p∈P ∧ 0<j ∧ j<h p ∧ 0<r ∧ r<p
    · obtain ⟨S,hS,hcard⟩:=Finset.exists_subset_card_eq (hgood p hc.1 j hc.2.1 hc.2.2.1 r hc.2.2.2.1 hc.2.2.2.2)
      exact ⟨S,fun _ _ _ _ _=>⟨hcard,hS⟩⟩
    · exact ⟨∅,fun hp hj hj' hr hr'=>False.elim (hc ⟨hp,hj,hj',hr,hr'⟩)⟩
  choose Pool hPool using hex
  let R:=P.biUnion (fun p=>(Finset.Ioo 0 (h p)).biUnion (fun j=>(Finset.Ioo 0 p).biUnion (Pool p j)))
  refine ⟨Pool,R,?_,?_⟩
  · dsimp [R]
    apply Finset.card_biUnion_le.trans
    calc
      _≤∑ p∈P,D*B*(h p-1):=by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.card_biUnion_le.trans
        calc
          _≤∑ j∈Finset.Ioo 0 (h p),D*B:=by
            apply Finset.sum_le_sum
            intro j hj
            apply Finset.card_biUnion_le.trans
            calc
              _≤∑ r∈Finset.Ioo 0 p,D:=by
                apply Finset.sum_le_sum
                intro r hr
                exact (hPool p j r hp (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2 (Finset.mem_Ioo.mp hr).1 (Finset.mem_Ioo.mp hr).2).1.le
              _≤D*B:=by
                simp [Nat.card_Ioo,Nat.mul_comm]
                apply Nat.mul_le_mul_right
                have hh:=hP p hp; omega
          _=_:=by simp [Nat.card_Ioo,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
      _=_:=by rw [Finset.mul_sum]
  · intro p hp j hj hj' r hr hr'
    obtain ⟨hc,hs⟩:=hPool p j r hp hj hj' hr hr'
    exact ⟨hc,hs,fun n hn=>Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_biUnion.mpr ⟨j,Finset.mem_Ioo.mpr ⟨hj,hj'⟩,Finset.mem_biUnion.mpr ⟨r,Finset.mem_Ioo.mpr ⟨hr,hr'⟩,hn⟩⟩⟩⟩
#print axioms preallocate_all_digits
end Erdos287
