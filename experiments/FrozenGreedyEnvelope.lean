import FrozenGreedyDeletion
open scoped BigOperators
namespace GreedyPrefixPack

/-- Old and frozen masks of the same cardinality. A feasible frozen
pattern exists by assumption; the new greedy mask loses at most
d+x in every preSites compared with the old greedy mask. -/
theorem frozen_greedy_prefix (U D F : Finset ℕ) (h : ℕ)
    (hF : F⊆U) (hFind : ∀ n∈F,n+1∉F) (hF0 : 0∉F)
    (hxh : F.card≤h)
    (hFeas : ∃ S⊆(U\(D∪blocked F)),S.card=h-F.card ∧ ∀ n∈S,n+1∉S)
    (hOld : ∃ G⊆U,G.card=h ∧ ∀ n∈G,n+1∉G) :
    ∃ G G' : Finset ℕ,G⊆U ∧ G'⊆U ∧ G.card=h ∧ G'.card=h ∧
      (∀ n∈G,n+1∉G) ∧ (∀ n∈G',n+1∉G') ∧ F⊆G' ∧
      (∀ n∈G'\F,n∉D∪blocked F) ∧
      (∀ T⊆U,T.card=h → (∀ n∈T,n+1∉T) → ∀ t,(preSites T t).card≤(preSites G t).card) ∧
      (∀ t,(preSites G' t).card≤(preSites G t).card ∧
        (preSites G t).card≤(preSites G' t).card+D.card+F.card) := by
  classical
  let V := U\(D∪blocked F)
  obtain ⟨G,hG,hGc,hGi,hGdom⟩ := greedy_site_prefix U h hOld
  obtain ⟨S,hS,hSc,hSi,hSdom⟩ := greedy_site_prefix V (h-F.card) hFeas
  let G' := F∪S
  have hFsub : F⊆blocked F := by
    intro n hn
    exact Finset.mem_biUnion.mpr ⟨n,hn,by simp [near]⟩
  have hSsub : S⊆U := fun n hn=>(Finset.mem_sdiff.mp (hS hn)).1
  have hdis : Disjoint F S := Finset.disjoint_left.mpr (fun n hn hns=>
    (Finset.mem_sdiff.mp (hS hns)).2 (Finset.mem_union_right _ (hFsub hn)))
  have hG' : G'⊆U := Finset.union_subset hF hSsub
  have hG'c : G'.card=h := by dsimp [G'];rw [Finset.card_union_of_disjoint hdis,hSc];omega
  have hG'i : ∀ n∈G',n+1∉G' := by
    intro n hn hn'
    rcases Finset.mem_union.mp hn with h|h <;> rcases Finset.mem_union.mp hn' with h'|h'
    · exact hFind n h h'
    · exact (Finset.mem_sdiff.mp (hS h')).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨n,h,by simp [near]⟩))
    · exact (Finset.mem_sdiff.mp (hS h)).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨n+1,h',by simp [near]⟩))
    · exact hSi n h h'
  refine ⟨G,G',hG,hG',hGc,hG'c,hGi,hG'i,Finset.subset_union_left,?_,?_,?_⟩
  · intro n hn
    have hh := Finset.mem_sdiff.mp hn
    rcases Finset.mem_union.mp hh.1 with hn|hn
    · exact False.elim (hh.2 hn)
    · exact (Finset.mem_sdiff.mp (hS hn)).2
  · intro T hT hTc hTi t
    have hh := hGdom T hT hTi t
    rw [min_eq_right (by rw [←hTc];exact Finset.card_filter_le _ _)] at hh
    exact hh
  · intro t
    let P := preSites G t
    let Q := preSites F t
    let E := if t+1∈F then 1 else 0
    let R := P\(D∪blocked F)
    have hR : R⊆V := by
      intro n hn
      obtain ⟨hp,hno⟩ := Finset.mem_sdiff.mp hn
      exact Finset.mem_sdiff.mpr ⟨hG (Finset.mem_filter.mp hp).1,hno⟩
    have hRi : ∀ n∈R,n+1∉R := fun n hn hh=>hGi n (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hh).1).1
    have hRt : preSites R t=R := by
      apply Finset.filter_true_of_mem
      intro n hn
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2
    have hPk : P.card≤h := by rw [←hGc];exact Finset.card_filter_le _ _
    have hQk : Q.card≤F.card := Finset.card_filter_le _ _
    have hFE : Q.card+E≤F.card := by
      by_cases he:t+1∈F
      · have hsub : Q⊆F.erase (t+1) := by
          intro n hn
          obtain ⟨hFn,hnt⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_erase.mpr ⟨by omega,hFn⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem he] at hc
        have hpos := Finset.card_pos.mpr ⟨t+1,he⟩
        simp [E,he];omega
      · simp [E,he];exact hQk
    have hblocked := blocked_prefix_budget G F t hGi
    have hPsplit : P.card=R.card+(P∩(D∪blocked F)).card := by
      exact (Finset.card_sdiff_add_card_inter P (D∪blocked F)).symm
    have hsub : P∩(D∪blocked F)⊆D∪(P∩blocked F) := by
      intro n hn
      obtain ⟨hp,hd⟩ := Finset.mem_inter.mp hn
      rcases Finset.mem_union.mp hd with hh|hh
      · exact Finset.mem_union_left _ hh
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp,hh⟩)
    have hc := Finset.card_le_card hsub
    have hb := Finset.card_union_le D (P∩blocked F)
    have hloss : P.card≤R.card+D.card+2*Q.card+E := by
      change (P∩blocked F).card≤2*Q.card+E at hblocked
      omega
    have hSpre := hSdom R hR hRi t
    rw [hRt] at hSpre
    have hGdom' := hGdom G' hG' hG'i t
    have hc' : (preSites G' t).card=Q.card+(preSites S t).card := by
      have hh : preSites G' t=Q∪preSites S t := by
        ext n
        simp [preSites,G',Q]
        tauto
      rw [hh,Finset.card_union_of_disjoint]
      exact hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [min_eq_right (by rw [←hG'c]; exact Finset.card_filter_le _ _)] at hGdom'
    constructor
    · exact hGdom'
    · change P.card≤(preSites G' t).card+D.card+F.card
      rw [hc']
      omega
#print axioms frozen_greedy_prefix
end GreedyPrefixPack

namespace GreedyPrefixPack
/-- Earliest greedy packs are true maximum reciprocal hole-mass
extremizers, and freezing d sites plus x holes costs at most
(d+x)/a. The frozen class must be feasible. -/
theorem frozen_greedy_max_mass (U D F : Finset ℕ) (a n h : ℕ)
    (ha : 0 < a) (hU : U⊆Finset.Ico a (a+n))
    (hF : F⊆U) (hFind : ∀ n∈F,n+1∉F) (hF0 : 0∉F) (hxh : F.card≤h)
    (hFeas : ∃ S⊆(U\(D∪blocked F)),S.card=h-F.card ∧ ∀ n∈S,n+1∉S)
    (hOld : ∃ G⊆U,G.card=h ∧ ∀ n∈G,n+1∉G) :
    ∃ G G' : Finset ℕ,G⊆U ∧ G'⊆U ∧ G.card=h ∧ G'.card=h ∧
      (∀ n∈G,n+1∉G) ∧ (∀ n∈G',n+1∉G') ∧ F⊆G' ∧
      (∀ n∈G'\F,n∉D∪blocked F) ∧
      (∀ T⊆U,T.card=h → (∀ n∈T,n+1∉T) → (∑ j∈T,(1:ℚ)/j)≤∑ j∈G,(1:ℚ)/j) ∧
      0≤(∑ j∈G,(1:ℚ)/j)-(∑ j∈G',(1:ℚ)/j) ∧
      (∑ j∈G,(1:ℚ)/j)-(∑ j∈G',(1:ℚ)/j)≤((D.card+F.card:ℕ):ℚ)/a := by
  obtain ⟨G,G',hG,hG',hGc,hG'c,hGi,hG'i,hF',hD,hdom,hpre⟩ :=
    frozen_greedy_prefix U D F h hF hFind hF0 hxh hFeas hOld
  have hcard : G.card=G'.card := hGc.trans hG'c.symm
  have hp : ∀ i < n,(G'.filter (fun j=>j≤a+i)).card≤(G.filter (fun j=>j≤a+i)).card ∧
      (G.filter (fun j=>j≤a+i)).card≤(G'.filter (fun j=>j≤a+i)).card+(D.card+F.card) := by
    intro i hi
    obtain ⟨h1,h2⟩ := hpre (a+i)
    exact ⟨h1,by simpa [preSites,Nat.add_assoc] using h2⟩
  obtain ⟨hl,hh⟩ := mask_prefix_mass_bound G G' a n (D.card+F.card) ha (hG.trans hU) (hG'.trans hU) hcard hp
  refine ⟨G,G',hG,hG',hGc,hG'c,hGi,hG'i,hF',hD,?_,hl,hh⟩
  intro T hT hTc hTi
  have hpt : ∀ i < n,(T.filter (fun j=>j≤a+i)).card≤(G.filter (fun j=>j≤a+i)).card ∧
      (G.filter (fun j=>j≤a+i)).card≤(T.filter (fun j=>j≤a+i)).card+h := by
    intro i hi
    have hh := hdom T hT hTc hTi (a+i)
    have hc : (G.filter (fun j=>j≤a+i)).card≤h := by rw [←hGc]; exact Finset.card_filter_le _ _
    exact ⟨hh,by omega⟩
  have hh := (mask_prefix_mass_bound G T a n h ha (hG.trans hU) (hT.trans hU) (hGc.trans hTc.symm) hpt).1
  linarith
#print axioms frozen_greedy_max_mass
end GreedyPrefixPack
