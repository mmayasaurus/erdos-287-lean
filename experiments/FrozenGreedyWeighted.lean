import FrozenGreedyLocal
import FrozenWeightedMass
import FrozenEnvelopeMass
open scoped BigOperators
namespace GreedyPrefixPack
/-- Earliest greedy packs are true maximum reciprocal hole-mass
extremizers, and freezing d sites plus x holes costs at most
a location-dependent weighted prefix sum. The frozen class must be feasible. -/
theorem frozen_greedy_max_mass_local (U D F : Finset ℕ) (a n h : ℕ)
    (ha : 0 < a) (hU : U⊆Finset.Ico a (a+n))
    (hF : F⊆U) (hFind : ∀ n∈F,n+1∉F) (hF0 : 0∉F) (hxh : F.card≤h)
    (hFeas : ∃ S⊆(U\(D∪blocked F)),S.card=h-F.card ∧ ∀ n∈S,n+1∉S)
    (hOld : ∃ G⊆U,G.card=h ∧ ∀ n∈G,n+1∉G) :
    ∃ G G' : Finset ℕ,G⊆U ∧ G'⊆U ∧ G.card=h ∧ G'.card=h ∧
      (∀ n∈G,n+1∉G) ∧ (∀ n∈G',n+1∉G') ∧ F⊆G' ∧
      (∀ n∈G'\F,n∉D∪blocked F) ∧
      (∀ T⊆U,T.card=h → (∀ n∈T,n+1∉T) → (∑ j∈T,(1:ℚ)/j)≤∑ j∈G,(1:ℚ)/j) ∧
      0≤(∑ j∈G,(1:ℚ)/j)-(∑ j∈G',(1:ℚ)/j) ∧
      (∑ j∈G,(1:ℚ)/j)-(∑ j∈G',(1:ℚ)/j)≤∑ i∈Finset.range n,((max (F.card-(preSites F (a+i)).card) ((preSites D (a+i)).card+(preSites F (a+i)).card+(if a+i+1∈F then 1 else 0)):ℕ):ℚ)*(1/((a+i:ℕ):ℚ)-1/((a+(i+1):ℕ):ℚ)) := by
  obtain ⟨G,G',hG,hG',hGc,hG'c,hGi,hG'i,hF',hD,hdom,hpre⟩ :=
    frozen_greedy_prefix_local U D F h hF hFind hF0 hxh hFeas hOld
  have hcard : G.card=G'.card := hGc.trans hG'c.symm
  have hp : ∀ i < n,(G'.filter (fun j=>j≤a+i)).card≤(G.filter (fun j=>j≤a+i)).card ∧
      (G.filter (fun j=>j≤a+i)).card≤(G'.filter (fun j=>j≤a+i)).card+max (F.card-(preSites F (a+i)).card) ((preSites D (a+i)).card+(preSites F (a+i)).card+(if a+i+1∈F then 1 else 0)) := by
    intro i hi
    obtain ⟨h1,h2⟩ := hpre (a+i)
    exact ⟨h1,by simpa [preSites,Nat.add_assoc] using h2⟩
  obtain ⟨hl,hh⟩ := mask_prefix_mass_local_bound G G' a n (fun i=>max (F.card-(preSites F (a+i)).card) ((preSites D (a+i)).card+(preSites F (a+i)).card+(if a+i+1∈F then 1 else 0))) ha (hG.trans hU) (hG'.trans hU) hcard hp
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
#print axioms frozen_greedy_max_mass_local
end GreedyPrefixPack
