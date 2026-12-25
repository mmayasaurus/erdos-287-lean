import GreedyFlipTransfer
open scoped BigOperators
section
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [DecidableEq G]
/-- If sufficiently large subsets of a region admit a nonempty zero-sum
subset, repeated removal packs disjoint zero-sum blocks. -/
theorem zero_pack (w : I→G) (U : Finset I) (b r : ℕ)
    (hb : 0<b)
    (hzero : ∀ A⊆U,b≤A.card → ∃ C⊆A,C.Nonempty ∧ (∑ i∈C,w i)=0 ∧ C.card≤b)
    (hsize : r*b≤U.card) :
    ∃ B : Fin r→Finset I,
      (∀ j,B j⊆U) ∧ (∀ j,(B j).Nonempty) ∧
      (∀ j,∑ i∈B j,w i=0) ∧
      (∀ i j,i≠j → Disjoint (B i) (B j)) := by
  induction r generalizing U with
  | zero =>
    exact ⟨fun _=>∅,by simp,by simp,by simp,by simp⟩
  | succ r ih =>
    have hU : b≤U.card := by rw [Nat.succ_mul] at hsize; omega
    obtain ⟨C,hCU,hCn,hCz,hCc⟩ := hzero U (Finset.Subset.refl _) hU
    let V := U\C
    have hV : V.card=U.card-C.card := Finset.card_sdiff_of_subset hCU
    have hVm : r*b≤V.card := by rw [Nat.succ_mul] at hsize; omega
    obtain ⟨D,hD,hDn,hDz,hDd⟩ := ih V (fun A hA hAb => hzero A (hA.trans Finset.sdiff_subset) hAb) hVm
    refine ⟨Fin.cons C D,?_,?_,?_,?_⟩
    · intro j; refine Fin.cases hCU (fun j=>?_ ) j
      exact (hD j).trans Finset.sdiff_subset
    · intro j; refine Fin.cases hCn hDn j
    · intro j; refine Fin.cases hCz hDz j
    · intro i j hij
      revert hij
      refine Fin.cases (motive:=fun i=>i≠j → Disjoint (Fin.cons (α:=fun _=>Finset I) C D i) (Fin.cons (α:=fun _=>Finset I) C D j)) ?_ (fun i=>?_) i
      · revert j
        intro j
        refine Fin.cases (by simp) (fun j _=>?_) j
        apply Finset.disjoint_left.mpr
        intro x hx hy
        exact (Finset.mem_sdiff.mp (hD j hy)).2 hx
      · revert j
        intro j
        refine Fin.cases (fun _=>?_) (fun j hj=>?_) j
        · apply Finset.disjoint_left.mpr
          intro x hx hy
          exact (Finset.mem_sdiff.mp (hD i hx)).2 hy
        · exact hDd i j (fun he=>hj (congrArg Fin.succ he))
#print axioms zero_pack

theorem packed_mask_lower_bound (w : I→G) (x : I→Bool) (U : Finset I) (b r : ℕ)
    (hb : 0<b)
    (hzero : ∀ A⊆U,b≤A.card → ∃ C⊆A,C.Nonempty ∧ (∑ i∈C,signedWeight w x i)=0 ∧ C.card≤b)
    (hsize : r*b≤U.card) :
    2^r≤Fintype.card {y : I→Bool // maskMass w y=maskMass w x} := by
  obtain ⟨B,hB,hBn,hBz,hBd⟩ := zero_pack (signedWeight w x) U b r hb hzero hsize
  simpa using independent_zero_flips w x B hBn hBd hBz
#print axioms packed_mask_lower_bound
end
