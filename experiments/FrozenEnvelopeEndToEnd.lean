import FrozenEnvelopeTransfer
open scoped BigOperators
namespace GreedyPrefixPack
/-- Interior mass of the old allowed-hole family implies a bracket
inside every feasible frozen class, subject to its additional-row
spacing assumptions. This joins the previously separate envelope
comparison and interpolation theorems. -/
theorem frozen_interior_fine_bracket (U F D : Finset ℕ) (a b N h q : ℕ) (v : ℕ→ℕ)
    (ha : 0 < a) (hab : a≤b)
    (hU : ∀ n∈U,a < n ∧ n < b)
    (hF : F⊆U) (hFi : ∀ n∈F,n+1∉F) (hFh : F.card≤h)
    (hv : StrictMono v)
    (hV : ∀ i < N,ConditionedHoles.allowed F a b (v i) ∧ v i∉D)
    (hcov : ∀ n∈U\(D∪blocked F),∃ i < N,v i=n)
    (hstep : ∀ i,i+1 < N → v (i+1)≤v i+q)
    (hFeas : ∃ S⊆(U\(D∪blocked F)),S.card=h-F.card ∧ ∀ n∈S,n+1∉S)
    (X Y : Finset ℕ) (hX : X⊆U) (hY : Y⊆U) (hXc : X.card=h) (hYc : Y.card=h)
    (hXi : ∀ n∈X,n+1∉X) (hYi : ∀ n∈Y,n+1∉Y)
    (T : ℚ) 
    (hlo : (∑ j∈X,(1:ℚ)/j)+((D.card+F.card:ℕ):ℚ)/a≤(∑ j∈Finset.Icc a b,(1:ℚ)/j)-T)
    (hhi : (∑ j∈Finset.Icc a b,(1:ℚ)/j)-T+((D.card+F.card:ℕ):ℚ)/a≤∑ j∈Y,(1:ℚ)/j) :
    ∃ z : Fin (h-F.card)→ℕ, ConditionedHoles.feasible v N (h-F.card) z ∧
      gapSafe (ConditionedHoles.keep F a b v z) a b ∧
      0≤T-(∑ j∈ConditionedHoles.keep F a b v z,(1:ℚ)/j) ∧
      T-(∑ j∈ConditionedHoles.keep F a b v z,(1:ℚ)/j)≤(q:ℚ)/((a+1:ℕ):ℚ)^2 := by
  classical
  let C := ∑ j∈Finset.Icc a b,(1:ℚ)/j
  have hU' : U⊆Finset.Ico a (a+(b-a+1)) := by
    intro j hj
    have hh := hU j hj
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have hF0 : 0∉F := by intro hh; have := hU 0 (hF hh);omega
  obtain ⟨A,B,hA,hB,hAc,hBc,hAi,hBi,hFA,hFB,hDA,hDB,hl,hh⟩ :=
    frozen_interior_bracket U D F a (b-a+1) h (C-T) ha hU' hF hFi hF0 hFh hFeas X Y hX hY hXc hYc hXi hYi hlo hhi
  obtain ⟨x,hx,hxe⟩ := enumerate_optional U F D A N (h-F.card) v hv hcov hA hFA (by omega) hAi hDA
  obtain ⟨y,hy,hye⟩ := enumerate_optional U F D B N (h-F.card) v hv hcov hB hFB (by omega) hBi hDB
  have hAm : (∑ j∈ConditionedHoles.keep F a b v x,(1:ℚ)/j)+(∑ j∈A,(1:ℚ)/j)=C := by
    unfold ConditionedHoles.keep
    rw [hxe]
    exact Finset.sum_sdiff (fun j hj=>Finset.mem_Icc.mpr ⟨(hU j (hA hj)).1.le,(hU j (hA hj)).2.le⟩)
  have hBm : (∑ j∈ConditionedHoles.keep F a b v y,(1:ℚ)/j)+(∑ j∈B,(1:ℚ)/j)=C := by
    unfold ConditionedHoles.keep
    rw [hye]
    exact Finset.sum_sdiff (fun j hj=>Finset.mem_Icc.mpr ⟨(hU j (hB hj)).1.le,(hU j (hB hj)).2.le⟩)
  have hFgap : ∀ n∈F,a < n ∧ n < b ∧ n+1∉F := fun j hj=>⟨(hU j (hF hj)).1,(hU j (hF hj)).2,hFi j hj⟩
  have hV' : ∀ i < N,ConditionedHoles.allowed F a b (v i) := fun i hi=>(hV i hi).1
  let C' := C-(∑ j∈F,(1:ℚ)/j)
  have hml := (ConditionedHoles.keep_mass_card F a b N (h-F.card) v hab hv hFgap hV' y hy).2
  have hmh := (ConditionedHoles.keep_mass_card F a b N (h-F.card) v hab hv hFgap hV' x hx).2
  have hmin : ∀ i < N,a+1≤v i := fun i hi=>(hV' i hi).1
  obtain ⟨z,hz,hlo',hhi'⟩ := ConditionedHoles.connected_mass_bracket v N (h-F.card) (a+1) q C' T hv (by omega) hmin hstep x y hx hy (by
    change ConditionedHoles.mass v C' y≤T
    rw [←hml]
    linarith) (by
    change T≤ConditionedHoles.mass v C' x
    rw [←hmh]
    linarith)
  have hgap := (ConditionedHoles.keep_valid F a b N (h-F.card) v hab hv hFgap hV' z hz).1
  have hmass := (ConditionedHoles.keep_mass_card F a b N (h-F.card) v hab hv hFgap hV' z hz).2
  refine ⟨z,hz,hgap,?_,?_⟩
  · rw [hmass];exact hlo'
  · rw [hmass,pow_two];exact hhi'
#print axioms frozen_interior_fine_bracket
end GreedyPrefixPack
