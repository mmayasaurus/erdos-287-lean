import FrozenGreedyTailLocal
import FrozenGreedyWeighted
import FrozenTwoSidedEnvelope
open scoped BigOperators
namespace GreedyPrefixPack
/-- Latest greedy packs minimize reciprocal hole mass. The frozen
class contains a mask within a location-sensitive weighted error. -/
theorem frozen_greedy_min_mass_local (U D F : Finset ℕ) (a n h : ℕ)
    (ha : 0 < a) (hU : U⊆Finset.Ico a (a+n))
    (hF : F⊆U) (hFind : ∀ n∈F,n+1∉F) (hF0 : 0∉F) (hxh : F.card≤h)
    (hFeas : ∃ S⊆(U\(D∪blocked F)),S.card=h-F.card ∧ ∀ n∈S,n+1∉S)
    (hOld : ∃ G⊆U,G.card=h ∧ ∀ n∈G,n+1∉G) :
    ∃ G G' : Finset ℕ,G⊆U ∧ G'⊆U ∧ G.card=h ∧ G'.card=h ∧
      (∀ n∈G,n+1∉G) ∧ (∀ n∈G',n+1∉G') ∧ F⊆G' ∧
      (∀ n∈G'\F,n∉D∪blocked F) ∧
      (∀ T⊆U,T.card=h → (∀ n∈T,n+1∉T) → (∑ j∈G,(1:ℚ)/j)≤∑ j∈T,(1:ℚ)/j) ∧
      0≤(∑ j∈G',(1:ℚ)/j)-(∑ j∈G,(1:ℚ)/j) ∧
      (∑ j∈G',(1:ℚ)/j)-(∑ j∈G,(1:ℚ)/j)≤∑ i∈Finset.range n,((max (F.card-(tailSites F (a+i+1)).card) ((tailSites D (a+i+1)).card+(tailSites F (a+i+1)).card+(if 0<a+i+1 ∧ a+i+1-1∈F then 1 else 0)):ℕ):ℚ)*(1/((a+i:ℕ):ℚ)-1/((a+(i+1):ℕ):ℚ)) := by
  have hUB : ∀ j∈U,j≤a+n := fun j hj=>(Finset.mem_Ico.mp (hU hj)).2.le
  obtain ⟨G,G',hG,hG',hGc,hG'c,hGi,hG'i,hF',hD,hdom,hpre⟩ :=
    frozen_greedy_tail_local U D F (a+n) h hUB hF hFind hF0 hxh hFeas hOld
  have hcard : G'.card=G.card := hG'c.trans hGc.symm
  have hp : ∀ i < n,(G.filter (fun j=>j≤a+i)).card≤(G'.filter (fun j=>j≤a+i)).card ∧
      (G'.filter (fun j=>j≤a+i)).card≤(G.filter (fun j=>j≤a+i)).card+max (F.card-(tailSites F (a+i+1)).card) ((tailSites D (a+i+1)).card+(tailSites F (a+i+1)).card+(if 0<a+i+1 ∧ a+i+1-1∈F then 1 else 0)) := by
    intro i hi
    obtain ⟨h1,h2⟩ := hpre (a+i+1)
    have h3 := prefix_tail_card G (a+i)
    have h4 := prefix_tail_card G' (a+i)
    change (preSites G (a+i)).card≤(preSites G' (a+i)).card ∧
      (preSites G' (a+i)).card≤(preSites G (a+i)).card+max (F.card-(tailSites F (a+i+1)).card) ((tailSites D (a+i+1)).card+(tailSites F (a+i+1)).card+(if 0<a+i+1 ∧ a+i+1-1∈F then 1 else 0))
    omega
  obtain ⟨hl,hh⟩ := mask_prefix_mass_local_bound G' G a n (fun i=>max (F.card-(tailSites F (a+i+1)).card) ((tailSites D (a+i+1)).card+(tailSites F (a+i+1)).card+(if 0<a+i+1 ∧ a+i+1-1∈F then 1 else 0))) ha (hG'.trans hU) (hG.trans hU) hcard hp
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
#print axioms frozen_greedy_min_mass_local
end GreedyPrefixPack
