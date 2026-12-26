import FrozenTwoSidedEnvelope
open scoped BigOperators
namespace GreedyPrefixPack
/-- If the target is strictly interior to the original feasible
hole-mass envelope by more than the freeze cost, a feasible frozen
class must still bracket it. The old and new masks have equal total
hole counts. -/
theorem frozen_interior_bracket (U D F : Finset ℕ) (a n h : ℕ) (T : ℚ)
    (ha : 0 < a) (hU : U⊆Finset.Ico a (a+n))
    (hF : F⊆U) (hFind : ∀ n∈F,n+1∉F) (hF0 : 0∉F) (hxh : F.card≤h)
    (hFeas : ∃ S⊆(U\(D∪blocked F)),S.card=h-F.card ∧ ∀ n∈S,n+1∉S)
    (X Y : Finset ℕ) (hX : X⊆U) (hY : Y⊆U) (hXc : X.card=h) (hYc : Y.card=h)
    (hXi : ∀ n∈X,n+1∉X) (hYi : ∀ n∈Y,n+1∉Y)
    (hlo : (∑ j∈X,(1:ℚ)/j)+((D.card+F.card:ℕ):ℚ)/a≤T)
    (hhi : T+((D.card+F.card:ℕ):ℚ)/a≤∑ j∈Y,(1:ℚ)/j) :
    ∃ A B : Finset ℕ,A⊆U ∧ B⊆U ∧ A.card=h ∧ B.card=h ∧
      (∀ n∈A,n+1∉A) ∧ (∀ n∈B,n+1∉B) ∧ F⊆A ∧ F⊆B ∧
      (∀ n∈A\F,n∉D∪blocked F) ∧ (∀ n∈B\F,n∉D∪blocked F) ∧
      (∑ j∈A,(1:ℚ)/j)≤T ∧ T≤∑ j∈B,(1:ℚ)/j := by
  have hOld : ∃ G⊆U,G.card=h ∧ ∀ n∈G,n+1∉G := ⟨X,hX,hXc,hXi⟩
  obtain ⟨G,A,hG,hA,hGc,hAc,hGi,hAi,hFA,hDA,hmin,hl1,hl2⟩ :=
    frozen_greedy_min_mass U D F a n h ha hU hF hFind hF0 hxh hFeas hOld
  obtain ⟨H,B,hH,hB,hHc,hBc,hHi,hBi,hFB,hDB,hmax,hh1,hh2⟩ :=
    frozen_greedy_max_mass U D F a n h ha hU hF hFind hF0 hxh hFeas hOld
  refine ⟨A,B,hA,hB,hAc,hBc,hAi,hBi,hFA,hFB,hDA,hDB,?_,?_⟩
  · have hh := hmin X hX hXc hXi
    linarith
  · have hh := hmax Y hY hYc hYi
    linarith
#print axioms frozen_interior_bracket
end GreedyPrefixPack
