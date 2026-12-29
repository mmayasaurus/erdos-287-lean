import CompactJointMenus
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Larger rows are solved first; lower rows need only be invisible
to larger moduli. Each local menu must cover arbitrary incoming targets. -/
theorem descending_menu_join (I:Finset ℕ) (U:ℕ→Finset ℕ) (w:ℕ→ℤ)
    (m:ℕ→ℤ) (N:ℤ)
    (hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (U i) (U j))
    (hcross:∀ i∈I,∀ j∈I,j < i →∀ d∈U j,m i∣w d)
    (hmenu:∀ i∈I,∀ R:ℤ,∃ T⊆U i,m i∣R+∑ d∈T,w d):
    ∃ T⊆I.biUnion U,∀ i∈I,m i∣N+∑ d∈T,w d := by
  classical
  induction I using Finset.strongInductionOn generalizing N with
  | _ I ih =>
    by_cases hI:I.Nonempty
    · let p:=I.max' hI
      have hp:p∈I:=Finset.max'_mem I hI
      let J:=I.erase p
      have hJ:J⊂I:=Finset.erase_ssubset hp
      have hsub:J⊆I:=Finset.erase_subset _ _
      obtain ⟨A,hA,hmod⟩:=hmenu p hp N
      obtain ⟨T,hT,ht⟩:=ih J hJ (N+∑ d∈A,w d)
        (fun i hi j hj hne=>hdis i (hsub hi) j (hsub hj) hne)
        (fun i hi j hj hjlt=>hcross i (hsub hi) j (hsub hj) hjlt)
        (fun i hi R=>hmenu i (hsub hi) R)
      have hd:Disjoint A T:=by
        rw [Finset.disjoint_left]
        intro d hda hdt
        obtain ⟨j,hj,hdj⟩:=Finset.mem_biUnion.mp (hT hdt)
        exact Finset.disjoint_left.mp (hdis p hp j (hsub hj) (Ne.symm (Finset.mem_erase.mp hj).1)) (hA hda) hdj
      refine ⟨A∪T,Finset.union_subset (hA.trans (fun d hd=>Finset.mem_biUnion.mpr ⟨p,hp,hd⟩)) (hT.trans ?_),?_⟩
      · intro d hd
        obtain ⟨j,hj,hdj⟩:=Finset.mem_biUnion.mp hd
        exact Finset.mem_biUnion.mpr ⟨j,hsub hj,hdj⟩
      · intro i hi
        rw [Finset.sum_union hd]
        by_cases he:i=p
        · subst i
          have hTzero:m p∣∑ d∈T,w d:=by
            apply Finset.dvd_sum
            intro d hd
            obtain ⟨j,hj,hdj⟩:=Finset.mem_biUnion.mp (hT hd)
            have hjlt:j<p:=lt_of_le_of_ne (Finset.le_max' I j (hsub hj)) (Finset.mem_erase.mp hj).1
            exact hcross p hp j (hsub hj) hjlt d hdj
          rw [←add_assoc]
          exact dvd_add hmod hTzero
        · have hj:i∈J:=Finset.mem_erase.mpr ⟨he,hi⟩
          rw [←add_assoc]
          exact ht i hj
    · have he:I=∅:=Finset.not_nonempty_iff_eq_empty.mp hI
      subst I
      exact ⟨∅,by simp,by simp⟩

theorem descending_menu_gap_lift (S I:Finset ℕ) (U:ℕ→Finset ℕ) (a M:ℕ) (w:ℕ→ℤ)
    (m:ℕ→ℤ) (hS:S⊆Finset.Icc a M) (hg:compactGapSafe S a M)
    (hprot:∀ d∈I.biUnion U,a<d∧d<M∧d-1∈S∧d+1∈S)
    (hsep:∀ d∈I.biUnion U,d+1∉I.biUnion U)
    (hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (U i) (U j))
    (hcross:∀ i∈I,∀ j∈I,j < i →∀ d∈U j,m i∣w d)
    (hmenu:∀ i∈I,∀ R:ℤ,∃ T⊆U i,m i∣R+∑ d∈T,w d):
    ∃ T⊆I.biUnion U,compactGapSafe ((S\(I.biUnion U))∪T) a M ∧
      ∀ i∈I,m i∣∑ d∈(S\(I.biUnion U))∪T,w d := by
  obtain ⟨T,hT,hm⟩:=descending_menu_join I U w m _ hdis hcross hmenu
  refine ⟨T,hT,(separated_replace_gap S (I.biUnion U) T a M hS hg hT hprot hsep).2,?_⟩
  intro i hi
  have hd:Disjoint (S\(I.biUnion U)) T:=Finset.disjoint_left.mpr (fun d hd ht=>(Finset.mem_sdiff.mp hd).2 (hT ht))
  rw [Finset.sum_union hd]
  exact hm i hi
#print axioms descending_menu_join
#print axioms descending_menu_gap_lift
end Erdos287.FreeLayerLift
