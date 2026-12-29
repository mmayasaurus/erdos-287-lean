import CompactFourSiteRepair
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Disjoint menus whose weights vanish in every other row can be
combined independently without disturbing the other target residues. -/
theorem independent_menu_join (I:Finset ℕ) (U:ℕ→Finset ℕ) (w:ℕ→ℤ)
    (m:ℕ→ℤ) (N:ℤ)
    (hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (U i) (U j))
    (hcross:∀ i∈I,∀ j∈I,i≠j→∀ d∈U j,m i∣w d)
    (hmenu:∀ i∈I,∃ T⊆U i,m i∣N+∑ d∈T,w d):
    ∃ T⊆I.biUnion U,∀ i∈I,m i∣N+∑ d∈T,w d := by
  classical
  choose V hV hmod using hmenu
  let A:ℕ→Finset ℕ:=fun i=>if hi:i∈I then V i hi else ∅
  have hA:∀ i∈I,A i⊆U i:=by
    intro i hi
    simpa [A,hi] using hV i hi
  refine ⟨I.biUnion A,?_,?_⟩
  · intro d hd
    obtain ⟨i,hi,hd⟩:=Finset.mem_biUnion.mp hd
    exact Finset.mem_biUnion.mpr ⟨i,hi,hA i hi hd⟩
  · intro i hi
    have hsi:A i⊆I.biUnion A:=fun d hd=>Finset.mem_biUnion.mpr ⟨i,hi,hd⟩
    have hrest:m i∣∑ d∈(I.biUnion A)\A i,w d:=by
      apply Finset.dvd_sum
      intro d hd
      obtain ⟨j,hj,hdj⟩:=Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hd).1
      have hne:i≠j:=by
        intro h
        subst j
        exact (Finset.mem_sdiff.mp hd).2 hdj
      exact hcross i hi j hj hne d (hA j hj hdj)
    have hself:m i∣N+∑ d∈A i,w d:=by simpa [A,hi] using hmod i hi
    have hsum:=Finset.sum_sdiff (f:=w) hsi
    have hh:=dvd_add hrest hself
    rw [←hsum]
    convert hh using 1 <;> ring
theorem joint_menu_gap_lift (S I:Finset ℕ) (U:ℕ→Finset ℕ) (a M:ℕ) (w:ℕ→ℤ)
    (m:ℕ→ℤ) (hS:S⊆Finset.Icc a M) (hg:compactGapSafe S a M)
    (hprot:∀ d∈I.biUnion U,a<d∧d<M∧d-1∈S∧d+1∈S)
    (hsep:∀ d∈I.biUnion U,d+1∉I.biUnion U)
    (hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (U i) (U j))
    (hcross:∀ i∈I,∀ j∈I,i≠j→∀ d∈U j,m i∣w d)
    (hmenu:∀ i∈I,∃ T⊆U i,m i∣(∑ d∈S\(I.biUnion U),w d)+∑ d∈T,w d):
    ∃ T⊆I.biUnion U,compactGapSafe ((S\(I.biUnion U))∪T) a M ∧
      ∀ i∈I,m i∣∑ d∈(S\(I.biUnion U))∪T,w d := by
  obtain ⟨T,hT,hm⟩:=independent_menu_join I U w m _ hdis hcross hmenu
  refine ⟨T,hT,(separated_replace_gap S (I.biUnion U) T a M hS hg hT hprot hsep).2,?_⟩
  intro i hi
  have hd:Disjoint (S\(I.biUnion U)) T:=Finset.disjoint_left.mpr (fun d hd ht=>(Finset.mem_sdiff.mp hd).2 (hT ht))
  rw [Finset.sum_union hd]
  exact hm i hi
#print axioms independent_menu_join
#print axioms joint_menu_gap_lift
end Erdos287.FreeLayerLift
