import TargetConditionedDual
import ProtectedEvenReservoirCheck
open scoped BigOperators
namespace Erdos287

/-- A finite subset-sum reserve that brackets a target has two
subsets differing by exactly one site that bracket it. -/
theorem subset_mass_single_crossing (U:Finset ℕ) (t:ℚ)
    (ht:0≤t) (hu:t≤gridMass U):
    (∃ A⊆U,gridMass A=t) ∨
    ∃ A⊆U,∃ d∈U, d∉A ∧ gridMass A<t ∧ t<gridMass (insert d A) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    left
    exact ⟨∅,by simp,by simp [gridMass] at hu ⊢;linarith⟩
  | @insert d U hd ih =>
    by_cases h:t≤gridMass U
    · rcases ih h with ⟨A,hA,he⟩|⟨A,hA,e,he,hn,hl,hh⟩
      · exact Or.inl ⟨A,hA.trans (Finset.subset_insert _ _),he⟩
      · exact Or.inr ⟨A,hA.trans (Finset.subset_insert _ _),e,Finset.mem_insert_of_mem he,hn,hl,hh⟩
    · by_cases hh:t=gridMass (insert d U)
      · left
        exact ⟨insert d U,subset_rfl,hh.symm⟩
      · right
        exact ⟨U,Finset.subset_insert _ _,d,Finset.mem_insert_self _ _,hd,lt_of_not_ge h,lt_of_le_of_ne hu hh⟩

/-- The exact fractional target is a convex mixture of two integral
masks that differ at only one reserve site. No high row needs to
change its arithmetic assignment. -/
theorem protected_reserve_single_fractional (I H U:Finset ℕ) (a b:ℕ)
    (hU:U⊆I\H) (hgood:∀ B⊆U,gapSafe (I\(H∪B)) a b)
    (P:Finset ℕ→Prop) (hP:∀ B⊆U,P (I\(H∪B)))
    (t:ℚ) (hlo:gridMass (I\(H∪U))≤t) (hhi:t≤gridMass (I\H)):
    ∃ S T:Finset ℕ,∃ lam:ℚ,
      gapSafe S a b ∧ gapSafe T a b ∧ P S ∧ P T ∧
      T⊆S ∧ (S\T).card≤1 ∧ 0≤lam ∧ lam≤1 ∧
      lam*gridMass S+(1-lam)*gridMass T=t := by
  classical
  have hmass (A:Finset ℕ) (hA:A⊆U) :
      gridMass (I\(H∪A))=gridMass (I\H)-gridMass A:=by
    have h:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) (hA.trans hU)
    have he:(I\H)\A=I\(H∪A):=by ext n;simp;tauto
    rw [he] at h
    unfold gridMass at *
    linarith
  have ht:0≤gridMass (I\H)-t:=by linarith
  have htU:gridMass (I\H)-t≤gridMass U:=by have h:=hmass U subset_rfl;linarith
  rcases subset_mass_single_crossing U (gridMass (I\H)-t) ht htU with
    ⟨A,hA,hAeq⟩|⟨A,hA,d,hd,hn,hl,hh⟩
  · let S:=I\(H∪A)
    have hs:gridMass S=t:=by dsimp [S];rw [hmass A hA,hAeq];ring
    exact ⟨S,S,1,hgood A hA,hgood A hA,hP A hA,hP A hA,subset_rfl,by simp,by norm_num,by norm_num,by simp [hs]⟩
  · let S:=I\(H∪A)
    let T:=I\(H∪insert d A)
    have hB:insert d A⊆U:=Finset.insert_subset_iff.mpr ⟨hd,hA⟩
    have hs:gridMass S>t:=by dsimp [S];rw [hmass A hA];linarith
    have ht:gridMass T<t:=by dsimp [T];rw [hmass _ hB];linarith
    have hdiff:0<gridMass S-gridMass T:=by linarith
    let lam:ℚ:=(t-gridMass T)/(gridMass S-gridMass T)
    have hlambda:0≤lam:=div_nonneg (by linarith) hdiff.le
    have hlamhi:lam≤1:=(div_le_one hdiff).mpr (by linarith)
    have hsub:T⊆S:=by
      intro n hn
      simp only [S,T,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,not_or] at hn ⊢
      tauto
    have hone:S\T⊆{d}:=by
      intro n hn
      simp only [S,T,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hn ⊢
      tauto
    refine ⟨S,T,lam,hgood A hA,hgood _ hB,hP A hA,hP _ hB,hsub,?_,hlambda,hlamhi,?_⟩
    · simpa using Finset.card_le_card hone
    · have he:lam*(gridMass S-gridMass T)=t-gridMass T:=div_mul_cancel₀ _ hdiff.ne'
      linarith [show lam*gridMass S+(1-lam)*gridMass T=lam*(gridMass S-gridMass T)+gridMass T by ring]

#print axioms subset_mass_single_crossing
#print axioms protected_reserve_single_fractional
end Erdos287
