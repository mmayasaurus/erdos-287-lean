import HighRowsDisjoint
open scoped BigOperators
namespace Erdos287

/-- Row-local congruence and a fixed geometric core give an exact
independent residual test. This is stated for arbitrary row weights
with cross-row divisibility proved separately for actual high powers. -/
theorem high_core_row_iff (I P C:Finset ℕ) (Q m w:ℕ→ℕ) (a M:ℕ)
    (hdis:(P:Set ℕ).PairwiseDisjoint (highRow I Q))
    (hzero:∀ p∈P,∀ n∈I,n∉highRow I Q p→m p∣w n)
    (hC:C⊆highCarrierSupport I P Q)
    (hendpoint:∀ n∈highCarrierSupport I P Q,n=a ∨ n=M→n∈C)
    (hcontact:∀ n∈highCarrierSupport I P Q,n+1∈highCarrierSupport I P Q→n∈C ∧ n+1∈C) :
    let H:=highCarrierSupport I P Q
    (∃ S⊆H,a∉H\S ∧ M∉H\S ∧ separatedHoles (H\S) ∧ ∀ p∈P,m p∣∑ n∈S,w n) ↔
    (∃ U⊆C,(a∈H→a∈U) ∧ (M∈H→M∈U) ∧
      (∀ n∈C,n+1∈C→n∈U ∨ n+1∈U) ∧
      ∀ p∈P,∃ V⊆highRow I Q p\C,m p∣∑ n∈(U∩highRow I Q p)∪V,w n) := by
  classical
  dsimp only
  let H:=highCarrierSupport I P Q
  let R:=highRow I Q
  have hHI:H⊆I:=by
    intro n hn
    obtain ⟨p,hp,hnp⟩:=Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hnp).1
  have hRH:∀ p∈P,R p⊆H:=fun p hp n hn=>Finset.mem_biUnion.mpr ⟨p,hp,hn⟩
  have hlocal (S:Finset ℕ) (hSI:S⊆I) (p:ℕ) (hp:p∈P) :
      m p∣∑ n∈S,w n ↔ m p∣∑ n∈S∩R p,w n := by
    have hz:m p∣∑ n∈S\R p,w n:=Finset.dvd_sum (fun n hn=>hzero p hp n (hSI (Finset.mem_sdiff.mp hn).1) (Finset.mem_sdiff.mp hn).2)
    have hs:=Finset.sum_sdiff (f:=w) (show S∩R p⊆S from Finset.inter_subset_left)
    have he:S\(S∩R p)=S\R p:=by ext n;simp
    rw [he] at hs
    rw [←hs]
    exact (Nat.dvd_add_iff_right hz).symm
  constructor
  · rintro ⟨S,hS,ha,hM,hsep,hpass⟩
    let U:=S∩C
    refine ⟨U,Finset.inter_subset_right,?_,?_,?_,?_⟩
    · intro hh
      exact Finset.mem_inter.mpr ⟨by by_contra h;exact ha (Finset.mem_sdiff.mpr ⟨hh,h⟩),hendpoint a hh (Or.inl rfl)⟩
    · intro hh
      exact Finset.mem_inter.mpr ⟨by by_contra h;exact hM (Finset.mem_sdiff.mpr ⟨hh,h⟩),hendpoint M hh (Or.inr rfl)⟩
    · intro n hn hn'
      by_contra! hh
      have h1:n∈H\S:=Finset.mem_sdiff.mpr ⟨hC hn,fun h=>hh.1 (Finset.mem_inter.mpr ⟨h,hn⟩)⟩
      have h2:n+1∈H\S:=Finset.mem_sdiff.mpr ⟨hC hn',fun h=>hh.2 (Finset.mem_inter.mpr ⟨h,hn'⟩)⟩
      exact hsep n h1 h2
    · intro p hp
      let V:=S∩(R p\C)
      refine ⟨V,Finset.inter_subset_right,?_⟩
      have he:(U∩R p)∪V=S∩R p:=by ext n;simp [U,V];tauto
      rw [he]
      exact (hlocal S (hS.trans hHI) p hp).mp (hpass p hp)
  · rintro ⟨U,hU,ha,hM,hcover,hlocalpass⟩
    have hex:∀ p:ℕ,∃ V:Finset ℕ,p∈P→V⊆R p\C ∧ m p∣∑ n∈(U∩R p)∪V,w n:=by
      intro p
      by_cases hp:p∈P
      · obtain ⟨V,hV,hpass⟩:=hlocalpass p hp
        exact ⟨V,fun _=>⟨hV,hpass⟩⟩
      · exact ⟨∅,fun hh=>False.elim (hp hh)⟩
    choose V hv using hex
    have hV:∀ p∈P,V p⊆R p\C:=fun p hp=>(hv p hp).1
    have hpass:∀ p∈P,m p∣∑ n∈(U∩R p)∪V p,w n:=fun p hp=>(hv p hp).2
    let W:=P.biUnion V
    let S:=U∪W
    have hWH:W⊆H\C:=by
      intro n hn
      obtain ⟨p,hp,hnp⟩:=Finset.mem_biUnion.mp hn
      obtain ⟨hnR,hnC⟩:=Finset.mem_sdiff.mp (hV p hp hnp)
      exact Finset.mem_sdiff.mpr ⟨hRH p hp hnR,hnC⟩
    have hS:S⊆H:=Finset.union_subset (hU.trans hC) (hWH.trans Finset.sdiff_subset)
    have hgeo:=isolated_high_geometry H C U W a M hC hU hWH hcontact ha hM hcover
    refine ⟨S,hS,hgeo.1,hgeo.2.1,hgeo.2.2,?_⟩
    · intro p hp
      apply (hlocal S (hS.trans hHI) p hp).mpr
      have he:S∩R p=(U∩R p)∪V p:=by
        ext n
        simp only [S,W,Finset.mem_inter,Finset.mem_union,Finset.mem_biUnion]
        constructor
        · rintro ⟨hnU|⟨q,hq,hnq⟩,hnR⟩
          · exact Or.inl ⟨hnU,hnR⟩
          · have hnRq: n∈R q:=(Finset.mem_sdiff.mp (hV q hq hnq)).1
            have he:p=q:=by by_contra! hne;exact (Finset.disjoint_left.mp (hdis hp hq hne)) hnR hnRq
            exact Or.inr (he.symm ▸ hnq)
        · rintro (⟨hnU,hnR⟩|hnV)
          · exact ⟨Or.inl hnU,hnR⟩
          · exact ⟨Or.inr ⟨p,hp,hnV⟩,(Finset.mem_sdiff.mp (hV p hp hnV)).1⟩
      rw [he]
      exact hpass p hp
#print axioms high_core_row_iff
end Erdos287
