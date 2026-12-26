import FrozenCoreBound
import FrozenIndependentGeometry
open scoped BigOperators
/-- Conditioning on a small core of adjacent free sites turns every
surviving branch into independent optional choices with forced anchors.
The exact integer target is split into fixed, forced, and optional sums. -/
theorem core_branch_residual (I F T X : Finset ℕ) (a b B K : ℕ)
    (hI : I=Finset.Icc a b) (hFT : Disjoint F T) (hsub : F∪T⊆I)
    (hX : X⊆adjacentCore T) (hT : ∀ n∈T,a≤n)
    (hg : gapSafe (F∪X∪(T\adjacentCore T)) a b) :
    ∃ R⊆T\adjacentCore T,
      (∃ Y⊆T,Y∩adjacentCore T=X ∧ gapSafe (F∪Y) a b ∧ ∑ n∈Y,B/n=K) ↔
      (∃ Z⊆(T\adjacentCore T)\R,
          (∑ n∈X,B/n)+(∑ n∈R,B/n)+(∑ n∈Z,B/n)=K) := by
  classical
  let H := adjacentCore T
  let U := T\H
  have hHT : H⊆T := adjacentCore_subset T
  have hXT : X⊆T := hX.trans hHT
  have hUT : U⊆T := Finset.sdiff_subset
  have hXU : Disjoint X U := Finset.disjoint_left.mpr (fun n hn hu=>(Finset.mem_sdiff.mp hu).2 (hX hn))
  have hFU : Disjoint F U := hFT.mono_right hUT
  have hFU' : Disjoint (F∪X) U := Finset.disjoint_union_left.mpr ⟨hFU,hXU⟩
  have hsub' : (F∪X)∪U⊆I := by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · rcases Finset.mem_union.mp h with hf|hx
      · exact hsub (Finset.mem_union_left _ hf)
      · exact hsub (Finset.mem_union_right _ (hXT hx))
    · exact hsub (Finset.mem_union_right _ (hUT h))
  obtain ⟨R,hRU,hR⟩ := independent_optional_gap I (F∪X) U a b
    (adjacentCore_independent T) hI hFU' hsub' hg (fun n hn=>hT n (hUT hn))
  refine ⟨R,hRU,?_⟩
  constructor
  · rintro ⟨Y,hYT,hYH,hYg,hYK⟩
    let V := Y\H
    have hVU : V⊆U := by
      intro n hn
      obtain ⟨hnY,hnH⟩ := Finset.mem_sdiff.mp hn
      exact Finset.mem_sdiff.mpr ⟨hYT hnY,hnH⟩
    have hy : X∪V=Y := by
      rw [←hYH]
      ext n
      simp only [V,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
      tauto
    have hygap : gapSafe ((F∪X)∪V) a b := by rw [Finset.union_assoc,hy];exact hYg
    have hRV := (hR V hVU).mp hygap
    have hZ : V\R⊆U\R := by
      intro n hn
      exact Finset.mem_sdiff.mpr ⟨hVU (Finset.mem_sdiff.mp hn).1,(Finset.mem_sdiff.mp hn).2⟩
    refine ⟨V\R,hZ,?_⟩
    have hd : Disjoint X V := hXU.mono_right hVU
    rw [←hy,Finset.sum_union hd] at hYK
    have hh := Finset.sum_sdiff (f:=fun n=>B/n) hRV
    omega
  · rintro ⟨Z,hZ,hZK⟩
    let V := R∪Z
    have hVU : V⊆U := Finset.union_subset hRU (hZ.trans Finset.sdiff_subset)
    have hVR : R⊆V := Finset.subset_union_left
    have hVg := (hR V hVU).mpr hVR
    let Y := X∪V
    have hYT : Y⊆T := Finset.union_subset hXT (hVU.trans hUT)
    have hYH : Y∩H=X := by
      ext n
      constructor
      · intro hn
        obtain ⟨hnY,hnH⟩ := Finset.mem_inter.mp hn
        rcases Finset.mem_union.mp hnY with hx|hv
        · exact hx
        · exact False.elim ((Finset.mem_sdiff.mp (hVU hv)).2 hnH)
      · intro hn
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hn,hX hn⟩
    have hd : Disjoint X V := hXU.mono_right hVU
    have hrz : Disjoint R Z := Finset.disjoint_left.mpr (fun n hn hz=>(Finset.mem_sdiff.mp (hZ hz)).2 hn)
    refine ⟨Y,hYT,hYH,?_,?_⟩
    · change gapSafe (F∪(X∪V)) a b
      rw [←Finset.union_assoc];exact hVg
    · change ∑ n∈X∪(R∪Z),B/n=K
      rw [Finset.sum_union hd,Finset.sum_union hrz]
      omega
#print axioms core_branch_residual
