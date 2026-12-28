import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- A finite family of demands can all be assigned disjoint finite
resources if each demand can avoid every previously reserved set of
the size permitted by the uniform resource budget. -/
theorem greedy_disjoint_menu_allocation {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (C H : ℕ) (P : ι → Finset α → Prop)
    (hI : I.card*C≤H)
    (hmenu : ∀ i∈I, ∀ S:Finset α, S.card≤H →
      ∃ T:Finset α, T.card≤C ∧ Disjoint S T ∧ P i T):
    ∃ T:ι→Finset α, (∀ i∈I, P i (T i) ∧ (T i).card≤C) ∧
      (↑I:Set ι).PairwiseDisjoint T := by
  classical
  have aux : ∀ J⊆I, ∃ T:ι→Finset α,
      (∀ i∈J,P i (T i)∧(T i).card≤C) ∧ (↑J:Set ι).PairwiseDisjoint T := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _=>∅,by simp,by simp⟩
    | @insert i J hi ih =>
      intro hsub
      have hJ:J⊆I:=Finset.Subset.trans (Finset.subset_insert i J) hsub
      obtain ⟨T,hT,hdis⟩:=ih hJ
      let S:=J.biUnion T
      have hS:S.card≤H:=by
        calc
          _≤∑ j∈J,(T j).card:=Finset.card_biUnion_le
          _≤∑ _j∈J,C:=Finset.sum_le_sum (fun j hj=>(hT j hj).2)
          _=J.card*C:=by simp
          _≤I.card*C:=Nat.mul_le_mul_right _ (Finset.card_le_card hJ)
          _≤H:=hI
      obtain ⟨U,hU,hSU,hPi⟩:=hmenu i (hsub (Finset.mem_insert_self _ _)) S hS
      let F:=fun j=>if j=i then U else T j
      refine ⟨F,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · simp [F,hPi,hU]
        · have hne:j≠i:=fun h=>hi (h ▸ hj)
          simpa [F,hne] using hT j hj
      · intro x hx y hy hxy
        change Disjoint (F x) (F y)
        change x∈insert i J at hx
        change y∈insert i J at hy
        rcases Finset.mem_insert.mp hx with rfl|hxJ
        · have hy':y∈J:=(Finset.mem_insert.mp hy).resolve_left (Ne.symm hxy)
          have hsubT:T y⊆S:=by intro z hz;exact Finset.mem_biUnion.mpr ⟨y,hy',hz⟩
          simpa [F,Ne.symm hxy] using hSU.symm.mono_right hsubT
        · rcases Finset.mem_insert.mp hy with rfl|hyJ
          · have hsubT:T x⊆S:=by intro z hz;exact Finset.mem_biUnion.mpr ⟨x,hxJ,hz⟩
            simpa [F,hxy] using hSU.mono_left hsubT
          · have hx':x≠i:=fun h=>hi (h ▸ hxJ)
            have hy':y≠i:=fun h=>hi (h ▸ hyJ)
            simpa [F,hx',hy'] using hdis hxJ hyJ hxy
  exact aux I (Finset.Subset.refl _)
#print axioms greedy_disjoint_menu_allocation
end Erdos287
