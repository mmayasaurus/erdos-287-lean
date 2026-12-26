import FrozenCoreReduce
open scoped BigOperators
/-- Exact reduction: at most 2C interacting free sites must be
conditioned on before all remaining geometry reduces to independent
optional choices. Branches whose maximal mask is gap-invalid are
discarded. -/
theorem bounded_core_residual (I F T : Finset ℕ) (a b B C K : ℕ)
    (hB : 0<B) (ha : 0<a) (hBC : B≤C*a*a)
    (hI : I=Finset.Icc a b) (hFT : Disjoint F T) (hsub : F∪T⊆I)
    (hT : ∀ n∈T,a≤n ∧ n∣B) :
    ∃ H⊆T,H.card≤2*C ∧
      ∀ X⊆H, (∃ Y⊆T,Y∩H=X ∧ gapSafe (F∪Y) a b ∧ ∑ n∈Y,B/n=K) ↔
      (gapSafe (F∪X∪(T\H)) a b ∧
        ∃ R⊆T\H, (∀ V⊆T\H,gapSafe (F∪X∪V) a b ↔ R⊆V) ∧
        ∃ Z⊆(T\H)\R,(∑ n∈X,B/n)+(∑ n∈R,B/n)+(∑ n∈Z,B/n)=K) := by
  classical
  let H := adjacentCore T
  have hHT : H⊆T := adjacentCore_subset T
  have hHc : H.card≤2*C := adjacentCore_card T B a C hB ha hBC hT
  refine ⟨H,hHT,hHc,?_⟩
  intro X hX
  have hXT := hX.trans hHT
  let U := T\H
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
  constructor
  · rintro ⟨Y,hYT,hYH,hYg,hYK⟩
    have hYU : Y\H⊆U := by
      intro n hn
      exact Finset.mem_sdiff.mpr ⟨hYT (Finset.mem_sdiff.mp hn).1,(Finset.mem_sdiff.mp hn).2⟩
    have hy : X∪(Y\H)=Y := by
      rw [←hYH]
      ext n; simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff];tauto
    have hmaxsub : F∪Y⊆F∪X∪U := by
      rw [←hy,Finset.union_assoc]
      exact Finset.union_subset_union (fun _ hn=>hn) (Finset.union_subset_union (fun _ hn=>hn) hYU)
    have hmax : gapSafe (F∪X∪U) a b :=
      ⟨hmaxsub hYg.1,hmaxsub hYg.2.1,fun i hi hj=>(hYg.2.2 i hi hj).imp (fun h=>hmaxsub h) (fun h=>hmaxsub h)⟩
    obtain ⟨R,hRU,hR⟩ := independent_optional_gap I (F∪X) U a b
      (adjacentCore_independent T) hI hFU' hsub' hmax (fun n hn=>(hT n (hUT hn)).1)
    have hVg : gapSafe (F∪X∪(Y\H)) a b := by rw [Finset.union_assoc,hy];exact hYg
    have hRV := (hR _ hYU).mp hVg
    have hZ : (Y\H)\R⊆U\R := by
      intro n hn
      exact Finset.mem_sdiff.mpr ⟨hYU (Finset.mem_sdiff.mp hn).1,(Finset.mem_sdiff.mp hn).2⟩
    refine ⟨hmax,R,hRU,hR,(Y\H)\R,hZ,?_⟩
    rw [←hy,Finset.sum_union (hXU.mono_right hYU)] at hYK
    have h := Finset.sum_sdiff (f:=fun n=>B/n) hRV
    omega
  · rintro ⟨hg,R,hRU,hR,Z,hZ,hZK⟩
    let V := R∪Z
    have hVU : V⊆U := Finset.union_subset hRU (hZ.trans Finset.sdiff_subset)
    have hVg := (hR V hVU).mpr Finset.subset_union_left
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
    have hrz : Disjoint R Z := Finset.disjoint_left.mpr (fun n hn hz=>(Finset.mem_sdiff.mp (hZ hz)).2 hn)
    refine ⟨Y,hYT,hYH,?_,?_⟩
    · change gapSafe (F∪(X∪V)) a b
      rw [←Finset.union_assoc];exact hVg
    · change ∑ n∈X∪(R∪Z),B/n=K
      rw [Finset.sum_union (hXU.mono_right hVU),Finset.sum_union hrz]
      omega
#print axioms bounded_core_residual
