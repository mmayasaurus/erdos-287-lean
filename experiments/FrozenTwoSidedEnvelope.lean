import FrozenGreedyTailEnvelope
open scoped BigOperators
namespace GreedyPrefixPack
theorem prefix_tail_card (S : Finset ℕ) (t : ℕ) :
    (preSites S t).card+(tailSites S (t+1)).card=S.card := by
  classical
  have hdis : Disjoint (preSites S t) (tailSites S (t+1)) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have h1 := (Finset.mem_filter.mp hn).2
    have h2 := (Finset.mem_filter.mp hm).2
    omega
  have he : preSites S t∪tailSites S (t+1)=S := by
    ext n
    simp only [preSites,tailSites,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      by_cases he:n≤t
      · exact Or.inl ⟨h,he⟩
      · exact Or.inr ⟨h,by omega⟩
  rw [←Finset.card_union_of_disjoint hdis,he]
#print axioms prefix_tail_card

/-- Latest greedy packs minimize reciprocal hole mass. The frozen
class contains a mask within (d+x)/a of this minimum as well. -/
theorem frozen_greedy_min_mass (U D F : Finset ℕ) (a n h : ℕ)
    (ha : 0 < a) (hU : U⊆Finset.Ico a (a+n))
    (hF : F⊆U) (hFind : ∀ n∈F,n+1∉F) (hF0 : 0∉F) (hxh : F.card≤h)
    (hFeas : ∃ S⊆(U\(D∪blocked F)),S.card=h-F.card ∧ ∀ n∈S,n+1∉S)
    (hOld : ∃ G⊆U,G.card=h ∧ ∀ n∈G,n+1∉G) :
    ∃ G G' : Finset ℕ,G⊆U ∧ G'⊆U ∧ G.card=h ∧ G'.card=h ∧
      (∀ n∈G,n+1∉G) ∧ (∀ n∈G',n+1∉G') ∧ F⊆G' ∧
      (∀ n∈G'\F,n∉D∪blocked F) ∧
      (∀ T⊆U,T.card=h → (∀ n∈T,n+1∉T) → (∑ j∈G,(1:ℚ)/j)≤∑ j∈T,(1:ℚ)/j) ∧
      0≤(∑ j∈G',(1:ℚ)/j)-(∑ j∈G,(1:ℚ)/j) ∧
      (∑ j∈G',(1:ℚ)/j)-(∑ j∈G,(1:ℚ)/j)≤((D.card+F.card:ℕ):ℚ)/a := by
  have hUB : ∀ j∈U,j≤a+n := fun j hj=>(Finset.mem_Ico.mp (hU hj)).2.le
  obtain ⟨G,G',hG,hG',hGc,hG'c,hGi,hG'i,hF',hD,hdom,hpre⟩ :=
    frozen_greedy_tail U D F (a+n) h hUB hF hFind hF0 hxh hFeas hOld
  have hcard : G'.card=G.card := hG'c.trans hGc.symm
  have hp : ∀ i < n,(G.filter (fun j=>j≤a+i)).card≤(G'.filter (fun j=>j≤a+i)).card ∧
      (G'.filter (fun j=>j≤a+i)).card≤(G.filter (fun j=>j≤a+i)).card+(D.card+F.card) := by
    intro i hi
    obtain ⟨h1,h2⟩ := hpre (a+i+1)
    have h3 := prefix_tail_card G (a+i)
    have h4 := prefix_tail_card G' (a+i)
    change (preSites G (a+i)).card≤(preSites G' (a+i)).card ∧
      (preSites G' (a+i)).card≤(preSites G (a+i)).card+(D.card+F.card)
    omega
  obtain ⟨hl,hh⟩ := mask_prefix_mass_bound G' G a n (D.card+F.card) ha (hG'.trans hU) (hG.trans hU) hcard hp
  refine ⟨G,G',hG,hG',hGc,hG'c,hGi,hG'i,hF',hD,?_,hl,hh⟩
  intro T hT hTc hTi
  have hpt : ∀ i < n,(G.filter (fun j=>j≤a+i)).card≤(T.filter (fun j=>j≤a+i)).card ∧
      (T.filter (fun j=>j≤a+i)).card≤(G.filter (fun j=>j≤a+i)).card+h := by
    intro i hi
    have hh := hdom T hT hTc hTi (a+i+1)
    have h1 := prefix_tail_card G (a+i)
    have h2 := prefix_tail_card T (a+i)
    have hc : (preSites T (a+i)).card≤h := by rw [←hTc]; exact Finset.card_filter_le _ _
    change (preSites G (a+i)).card≤(preSites T (a+i)).card ∧
      (preSites T (a+i)).card≤(preSites G (a+i)).card+h
    omega
  have hh := (mask_prefix_mass_bound T G a n h ha (hT.trans hU) (hG.trans hU) (hTc.trans hGc.symm) hpt).1
  linarith
#print axioms frozen_greedy_min_mass
end GreedyPrefixPack
