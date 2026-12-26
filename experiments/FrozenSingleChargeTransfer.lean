import FrozenSingleCharge
open scoped BigOperators
namespace GreedyPrefixPack
/-- Baseline fixed omissions cost nothing in the envelope comparison:
only new forced omissions and newly blocked optional sites are charged.
The feasibility of the newly frozen class is still an explicit hypothesis. -/
theorem incremental_single_charge_bracket (U F0 F D : Finset ℕ) (a b N h q : ℕ) (v : ℕ→ℕ)
    (ha : 0<a) (hab1 : a+1≤b)
    (hU : ∀ n∈U,ConditionedHoles.allowed F0 a b n)
    (hF0 : ∀ n∈F0,a<n ∧ n<b ∧ n+1∉F0)
    (hFD : F⊆D) (hF : F⊆U) (hFi : ∀ n∈F,n+1∉F) (hFh : F.card≤h)
    (hv : StrictMono v)
    (hV : ∀ i<N,ConditionedHoles.allowed (F0∪F) a b (v i) ∧ v i∉D)
    (hcov : ∀ n∈U\(D∪blocked F),∃ i<N,v i=n)
    (hstep : ∀ i,i+1<N → v (i+1)≤v i+q)
    (hFeas : ∃ S⊆(U\(D∪blocked F)),S.card=h-F.card ∧ ∀ n∈S,n+1∉S)
    (X Y : Finset ℕ) (hX : X⊆U) (hY : Y⊆U) (hXc : X.card=h) (hYc : Y.card=h)
    (hXi : ∀ n∈X,n+1∉X) (hYi : ∀ n∈Y,n+1∉Y)
    (T : ℚ)
    (hlo : (∑ j∈X,(1:ℚ)/j)+(D.card:ℚ)*(1/((a+1:ℕ):ℚ)-1/(b:ℚ))≤(∑ j∈Finset.Icc a b,(1:ℚ)/j)-(∑ j∈F0,(1:ℚ)/j)-T)
    (hhi : (∑ j∈Finset.Icc a b,(1:ℚ)/j)-(∑ j∈F0,(1:ℚ)/j)-T+(D.card:ℚ)*(1/((a+1:ℕ):ℚ)-1/(b:ℚ))≤∑ j∈Y,(1:ℚ)/j) :
    ∃ z : Fin (h-F.card)→ℕ, ConditionedHoles.feasible v N (h-F.card) z ∧
      gapSafe (ConditionedHoles.keep (F0∪F) a b v z) a b ∧
      (ConditionedHoles.keep (F0∪F) a b v z).card=b-a+1-F0.card-h ∧
      0≤T-(∑ j∈ConditionedHoles.keep (F0∪F) a b v z,(1:ℚ)/j) ∧
      T-(∑ j∈ConditionedHoles.keep (F0∪F) a b v z,(1:ℚ)/j)≤(q:ℚ)/((a+1:ℕ):ℚ)^2 := by
  classical
  have hab : a≤b := by omega
  have hbound : a+1+(b-(a+1))=b := by omega
  let C := (∑ j∈Finset.Icc a b,(1:ℚ)/j)-(∑ j∈F0,(1:ℚ)/j)
  have hU' : U⊆Finset.Ico (a+1) (a+1+(b-(a+1))) := by
    intro j hj
    have hh := hU j hj
    obtain ⟨hja,hjb,_,_,_⟩ := hh
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have hzF : 0∉F := by intro hh; have := (hU 0 (hF hh)).1;omega
  obtain ⟨A,B,hA,hB,hAc,hBc,hAi,hBi,hFA,hFB,hlA,hlB,hl,hh⟩ :=
    frozen_single_charge_bracket U D F (a+1) (b-(a+1)) h (C-T) (by omega) hU' hFD hF hFi hzF hFh hFeas X Y hX hY hXc hYc hXi hYi (by rw [hbound]; exact hlo) (by rw [hbound]; exact hhi)
  obtain ⟨x,hx,hxe⟩ := enumerate_optional U F D A N (h-F.card) v hv hcov hA hFA (by omega) hAi hlA
  obtain ⟨y,hy,hye⟩ := enumerate_optional U F D B N (h-F.card) v hv hcov hB hFB (by omega) hBi hlB
  have hdis (S : Finset ℕ) (hS : S⊆U) : Disjoint F0 S :=
    Finset.disjoint_left.mpr (fun j hj hk=>(hU j (hS hk)).2.2.1 hj)
  have hsub (S : Finset ℕ) (hS : S⊆U) : F0∪S⊆Finset.Icc a b := by
    intro j hj
    rcases Finset.mem_union.mp hj with hf|hs
    · exact Finset.mem_Icc.mpr ⟨(hF0 j hf).1.le,(hF0 j hf).2.1.le⟩
    · exact Finset.mem_Icc.mpr ⟨(hU j (hS hs)).1.le,(hU j (hS hs)).2.1.le⟩
  have hAm : (∑ j∈ConditionedHoles.keep (F0∪F) a b v x,(1:ℚ)/j)+(∑ j∈A,(1:ℚ)/j)=C := by
    unfold ConditionedHoles.keep
    rw [Finset.union_assoc,hxe]
    have hs := Finset.sum_sdiff (f:=fun j : ℕ=>(1:ℚ)/j) (hsub A hA)
    rw [Finset.sum_union (hdis A hA)] at hs
    dsimp [C];linarith
  have hBm : (∑ j∈ConditionedHoles.keep (F0∪F) a b v y,(1:ℚ)/j)+(∑ j∈B,(1:ℚ)/j)=C := by
    unfold ConditionedHoles.keep
    rw [Finset.union_assoc,hye]
    have hs := Finset.sum_sdiff (f:=fun j : ℕ=>(1:ℚ)/j) (hsub B hB)
    rw [Finset.sum_union (hdis B hB)] at hs
    dsimp [C];linarith
  have hFgap : ∀ n∈F0∪F,a<n ∧ n<b ∧ n+1∉F0∪F := by
    intro n hn
    rcases Finset.mem_union.mp hn with hf|hf
    · obtain ⟨ha',hb',hi⟩ := hF0 n hf
      refine ⟨ha',hb',?_⟩
      intro hn'
      rcases Finset.mem_union.mp hn' with h0|h1
      · exact hi h0
      · exact (hU (n+1) (hF h1)).2.2.2.1 (by simpa using hf)
    · obtain ⟨ha',hb',_,_,hi⟩ := hU n (hF hf)
      refine ⟨ha',hb',?_⟩
      intro hn'
      exact (Finset.mem_union.mp hn').elim hi (hFi n hf)
  have hV' : ∀ i<N,ConditionedHoles.allowed (F0∪F) a b (v i) := fun i hi=>(hV i hi).1
  let C' := (∑ j∈Finset.Icc a b,(1:ℚ)/j)-(∑ j∈F0∪F,(1:ℚ)/j)
  have hml := (ConditionedHoles.keep_mass_card (F0∪F) a b N (h-F.card) v hab hv hFgap hV' y hy).2
  have hmh := (ConditionedHoles.keep_mass_card (F0∪F) a b N (h-F.card) v hab hv hFgap hV' x hx).2
  have hmin : ∀ i<N,a+1≤v i := fun i hi=>(hV' i hi).1
  obtain ⟨z,hz,hlo',hhi'⟩ := ConditionedHoles.connected_mass_bracket v N (h-F.card) (a+1) q C' T hv (by omega) hmin hstep x y hx hy (by
    change ConditionedHoles.mass v C' y≤T
    rw [←hml];linarith) (by
    change T≤ConditionedHoles.mass v C' x
    rw [←hmh];linarith)
  have hgap := (ConditionedHoles.keep_valid (F0∪F) a b N (h-F.card) v hab hv hFgap hV' z hz).1
  obtain ⟨hc,hm⟩ := ConditionedHoles.keep_mass_card (F0∪F) a b N (h-F.card) v hab hv hFgap hV' z hz
  rw [Finset.card_union_of_disjoint (hdis F hF)] at hc
  refine ⟨z,hz,hgap,by omega,?_,?_⟩
  · rw [hm];exact hlo'
  · rw [hm,pow_two];exact hhi'
#print axioms incremental_single_charge_bracket
end GreedyPrefixPack

namespace GreedyPrefixPack
/-- With baseline forced holes already present, the margin needed
for simultaneous row-preserving interpolation involves no baseline
hole count. The new row support and new frozen omissions suffice. -/
theorem incremental_single_charge_rows_bracket {R : Type*} [DecidableEq R] {G : Type*}
    [AddCommGroup G] [DecidableEq G]
    (rows : Finset R) (mark : R→Finset ℕ) (w : R→ℕ→G)
    (U F0 F D : Finset ℕ) (a b N h : ℕ) (v : ℕ→ℕ)
    (ha : 0<a) (hab1 : a+1≤b)
    (hU : ∀ n∈U,ConditionedHoles.allowed F0 a b n)
    (hF0 : ∀ n∈F0,a<n ∧ n<b ∧ n+1∉F0)
    (hF : F⊆U) (hFi : ∀ n∈F,n+1∉F) (hFh : F.card≤h)
    (hv : StrictMono v)
    (hV : ∀ i<N,ConditionedHoles.allowed (F0∪F) a b (v i) ∧ v i∉D)
    (hcov : ∀ n∈U\(D∪blocked F),∃ i<N,v i=n)
    (hcover : ∀ n,ConditionedHoles.allowed (F0∪F) a b n → n∉D → ∃ i<N,v i=n)
    (hbase : ∀ d∈F0,∃ p,p.Prime ∧ 7<p ∧ (d=p ∨ d=2*p))
    (hFD : F⊆D) (hD : D⊆rows.biUnion mark)
    (hsep : ∀ r∈rows,∀ u∈mark r,∀ t∈mark r,u<t → u+60*rows.card+2<t)
    (hw : ∀ r∈rows,∀ n∈Finset.Icc a b,w r n≠0 → n∈D)
    (hFeas : ∃ S⊆(U\(D∪blocked F)),S.card=h-F.card ∧ ∀ n∈S,n+1∉S)
    (x0 : Fin (h-F.card)→ℕ) (hx0 : ConditionedHoles.feasible v N (h-F.card) x0)
    (X Y : Finset ℕ) (hX : X⊆U) (hY : Y⊆U) (hXc : X.card=h) (hYc : Y.card=h)
    (hXi : ∀ n∈X,n+1∉X) (hYi : ∀ n∈Y,n+1∉Y)
    (T : ℚ)
    (hlo : (∑ j∈X,(1:ℚ)/j)+(D.card:ℚ)*(1/((a+1:ℕ):ℚ)-1/(b:ℚ))≤(∑ j∈Finset.Icc a b,(1:ℚ)/j)-(∑ j∈F0,(1:ℚ)/j)-T)
    (hhi : (∑ j∈Finset.Icc a b,(1:ℚ)/j)-(∑ j∈F0,(1:ℚ)/j)-T+(D.card:ℚ)*(1/((a+1:ℕ):ℚ)-1/(b:ℚ))≤∑ j∈Y,(1:ℚ)/j) :
    ∃ z : Fin (h-F.card)→ℕ, ConditionedHoles.feasible v N (h-F.card) z ∧
      gapSafe (ConditionedHoles.keep (F0∪F) a b v z) a b ∧
      (ConditionedHoles.keep (F0∪F) a b v z).card=b-a+1-F0.card-h ∧
      (∀ r∈rows,(∑ n∈ConditionedHoles.keep (F0∪F) a b v z,w r n)=∑ n∈ConditionedHoles.keep (F0∪F) a b v x0,w r n) ∧
      0≤T-(∑ j∈ConditionedHoles.keep (F0∪F) a b v z,(1:ℚ)/j) ∧
      T-(∑ j∈ConditionedHoles.keep (F0∪F) a b v z,(1:ℚ)/j)≤((60*(rows.card+1):ℕ):ℚ)/((a+1:ℕ):ℚ)^2 := by
  have hFsub : F0∪F⊆F0∪D := by
    intro n hn
    exact (Finset.mem_union.mp hn).elim (Finset.mem_union_left D) (fun h=>Finset.mem_union_right F0 (hFD h))
  have hstep := ConditionedHoles.frozen_rows_allowed_gap rows mark F0 (F0∪F) D a b N v hv hV hcover hbase hFsub hD hsep
  obtain ⟨z,hz,hzg,hzc,hlo',hhi'⟩ := incremental_single_charge_bracket U F0 F D a b N h (60*(rows.card+1)) v ha hab1 hU hF0 hFD hF hFi hFh hv hV hcov hstep hFeas X Y hX hY hXc hYc hXi hYi T hlo hhi
  refine ⟨z,hz,hzg,hzc,?_,hlo',hhi'⟩
  intro r hr
  exact ConditionedHoles.frozen_rows_preserve (F0∪F) D a b N (h-F.card) v (w r) hV (hw r hr) z x0 hz hx0
#print axioms incremental_single_charge_rows_bracket
end GreedyPrefixPack
