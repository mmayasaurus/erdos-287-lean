import FrozenVariableCard
open scoped BigOperators
namespace GreedyPrefixPack
/-- Repair any independent baseline omitted mask around a compatible
frozen assignment. Lost holes are bounded by one per retained mark
and two per newly omitted mark. No search over the configuration space. -/
theorem variable_repair (U F R H : Finset ℕ)
    (hF : F⊆U) (hH : H⊆U) (hFR : Disjoint F R)
    (hFi : ∀ n∈F,n+1∉F) (hHi : ∀ n∈H,n+1∉H) :
    ∃ G : Finset ℕ,G⊆U ∧ F⊆G ∧ Disjoint R G ∧
      (∀ n∈G,n+1∉G) ∧ H.card≤G.card+R.card+F.card ∧
      (H\G).card≤R.card+2*F.card := by
  classical
  let Q := H\(R∪blocked F)
  let G := F∪Q
  have hFsub : F⊆blocked F := by
    intro n hn
    exact Finset.mem_biUnion.mpr ⟨n,hn,by simp [near]⟩
  have hQsub : Q⊆H := Finset.sdiff_subset
  have hdis : Disjoint F Q := Finset.disjoint_left.mpr (fun n hn hq=>
    (Finset.mem_sdiff.mp hq).2 (Finset.mem_union_right _ (hFsub hn)))
  have hGsub : G⊆U := Finset.union_subset hF (hQsub.trans hH)
  have hRG : Disjoint R G := by
    apply Finset.disjoint_left.mpr
    intro n hn hg
    rcases Finset.mem_union.mp hg with hf|hq
    · exact (Finset.disjoint_left.mp hFR) hf hn
    · exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_union_left _ hn)
  have hGi : ∀ n∈G,n+1∉G := by
    intro n hn hm
    rcases Finset.mem_union.mp hn with h|h <;> rcases Finset.mem_union.mp hm with h'|h'
    · exact hFi n h h'
    · exact (Finset.mem_sdiff.mp h').2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨n,h,by simp [near]⟩))
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨n+1,h',by simp [near]⟩))
    · exact hHi n (hQsub h) (hQsub h')
  have hb : (H∩blocked F).card≤2*F.card := by
    have hs : H∩blocked F⊆F.biUnion (fun n=>H∩near n) := by
      intro n hn
      obtain ⟨hnH,hnF⟩ := Finset.mem_inter.mp hn
      obtain ⟨j,hj,hnj⟩ := Finset.mem_biUnion.mp hnF
      exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_inter.mpr ⟨hnH,hnj⟩⟩
    apply (Finset.card_le_card hs).trans
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ n∈F,2 := Finset.sum_le_sum (fun n _=>independent_three_bound H n hHi)
      _ = _ := by simp [Nat.mul_comm]
  have hc : (H∩(R∪blocked F)).card≤R.card+2*F.card := by
    have hsub : H∩(R∪blocked F)⊆R∪(H∩blocked F) := by
      intro n hn
      obtain ⟨hh,hn⟩ := Finset.mem_inter.mp hn
      rcases Finset.mem_union.mp hn with hr|hf
      · exact Finset.mem_union_left _ hr
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hh,hf⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le R (H∩blocked F)
    omega
  have hQcard : Q.card+(H∩(R∪blocked F)).card=H.card := Finset.card_sdiff_add_card_inter _ _
  have hGcard : G.card=F.card+Q.card := Finset.card_union_of_disjoint hdis
  have hLost : H\G⊆H∩(R∪blocked F) := by
    intro n hn
    obtain ⟨hnH,hnG⟩ := Finset.mem_sdiff.mp hn
    refine Finset.mem_inter.mpr ⟨hnH,?_⟩
    by_contra h
    exact hnG (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hnH,h⟩))
  have hl := Finset.card_le_card hLost
  exact ⟨G,hGsub,Finset.subset_union_left,hRG,hGi,by omega,by omega⟩
#print axioms variable_repair

/-- Any actual independent interior holes can be removed from the
interval, producing a gap-safe retained denominator list. -/
theorem independent_hole_keep (F : Finset ℕ) (a b : ℕ) (hab : a≤b)
    (hF : ∀ n∈F,a<n ∧ n<b) (hFi : ∀ n∈F,n+1∉F) :
    gapSafe (Finset.Icc a b\F) a b := by
  refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hab⟩,?_⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hab,le_rfl⟩,?_⟩,?_⟩
  · intro hn; have := (hF a hn).1;omega
  · intro hn; have := (hF b hn).2;omega
  · intro i hi hib
    by_cases hn:i∈F
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hFi i hn⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hib.le⟩,hn⟩)
#print axioms independent_hole_keep
end GreedyPrefixPack
