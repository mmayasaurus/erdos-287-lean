import FrozenGreedySpan
import IncrementalFrozenEnvelope
open scoped BigOperators
namespace GreedyPrefixPack
/-- Every newly fixed omission is already blocked, so deleting it
from the separately charged set does not change the optional pool. -/
theorem frozen_single_charge_pool (D F : Finset ℕ) :
    (D\F)∪blocked F=D∪blocked F := by
  classical
  have hf : F⊆blocked F := by
    intro n hn
    exact Finset.mem_biUnion.mpr ⟨n,hn,by simp [near]⟩
  ext n
  simp only [Finset.mem_union,Finset.mem_sdiff]
  constructor
  · rintro (⟨hd,_⟩|hb)
    · exact Or.inl hd
    · exact Or.inr hb
  · rintro (hd|hb)
    · by_cases hn:n∈F
      · exact Or.inr (hf hn)
      · exact Or.inl ⟨hd,hn⟩
    · exact Or.inr hb
#print axioms frozen_single_charge_pool

/-- The two envelope shifts cost only the number of newly fixed sites,
not the number of additional geometric neighbors blocked. -/
theorem frozen_single_charge_bracket (U D F : Finset ℕ) (a n h : ℕ) (T : ℚ)
    (ha : 0<a) (hU : U⊆Finset.Ico a (a+n))
    (hFD : F⊆D) (hF : F⊆U) (hFind : ∀ n∈F,n+1∉F) (hF0 : 0∉F) (hxh : F.card≤h)
    (hFeas : ∃ S⊆(U\(D∪blocked F)),S.card=h-F.card ∧ ∀ n∈S,n+1∉S)
    (X Y : Finset ℕ) (hX : X⊆U) (hY : Y⊆U) (hXc : X.card=h) (hYc : Y.card=h)
    (hXi : ∀ n∈X,n+1∉X) (hYi : ∀ n∈Y,n+1∉Y)
    (hlo : (∑ j∈X,(1:ℚ)/j)+(D.card:ℚ)*(1/(a:ℚ)-1/((a+n:ℕ):ℚ))≤T)
    (hhi : T+(D.card:ℚ)*(1/(a:ℚ)-1/((a+n:ℕ):ℚ))≤∑ j∈Y,(1:ℚ)/j) :
    ∃ A B : Finset ℕ,A⊆U ∧ B⊆U ∧ A.card=h ∧ B.card=h ∧
      (∀ n∈A,n+1∉A) ∧ (∀ n∈B,n+1∉B) ∧ F⊆A ∧ F⊆B ∧
      (∀ n∈A\F,n∉D∪blocked F) ∧ (∀ n∈B\F,n∉D∪blocked F) ∧
      (∑ j∈A,(1:ℚ)/j)≤T ∧ T≤∑ j∈B,(1:ℚ)/j := by
  classical
  have hp := frozen_single_charge_pool D F
  have hFeas' : ∃ S⊆(U\((D\F)∪blocked F)),S.card=h-F.card ∧ ∀ n∈S,n+1∉S := by rwa [hp]
  have hc : (D\F).card+F.card=D.card := by rw [Finset.card_sdiff_of_subset hFD]; exact Nat.sub_add_cancel (Finset.card_le_card hFD)
  have hOld : ∃ G⊆U,G.card=h ∧ ∀ n∈G,n+1∉G := ⟨X,hX,hXc,hXi⟩
  obtain ⟨G,A,hG,hA,hGc,hAc,hGi,hAi,hFA,hDA,hmin,hl1,hl2⟩ :=
    frozen_greedy_min_mass_span U (D\F) F a n h ha hU hF hFind hF0 hxh hFeas' hOld
  obtain ⟨H,B,hH,hB,hHc,hBc,hHi,hBi,hFB,hDB,hmax,hh1,hh2⟩ :=
    frozen_greedy_max_mass_span U (D\F) F a n h ha hU hF hFind hF0 hxh hFeas' hOld
  rw [hc] at hl2 hh2
  rw [hp] at hDA hDB
  refine ⟨A,B,hA,hB,hAc,hBc,hAi,hBi,hFA,hFB,hDA,hDB,?_,?_⟩
  · have hh := hmin X hX hXc hXi
    linarith
  · have hh := hmax Y hY hYc hYi
    linarith
#print axioms frozen_single_charge_bracket
end GreedyPrefixPack
