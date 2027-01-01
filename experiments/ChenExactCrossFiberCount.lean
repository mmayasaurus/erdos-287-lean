import ChenFiberCrossDemands
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- An exact two-row count with cross constraints. The inner fiber
is filtered using the actual mandatory-neighbor demand from the
outer row. The count avoids a full powerset on the combined set. -/
theorem exact_cross_fiber_count (U V:Finset ℕ) (w:ℕ→ℚ) (x y:ℚ) (a M:ℕ)
    (hd:Disjoint U V) (hcover:U∪V=Finset.Icc a M)
    (hr:∀ A⊆U,∀ B⊆U,∀ C⊆V,∀ D⊆V,
      (∑ n∈A,w n)+(∑ n∈C,w n)=(∑ n∈B,w n)+(∑ n∈D,w n) →
        (∑ n∈A,w n)=(∑ n∈B,w n))
    (hx:(reciprocalMassFiber U w x).Nonempty) (hy:(reciprocalMassFiber V w y).Nonempty):
    ((reciprocalMassFiber (U∪V) w (x+y)).filter (fun S=>gapSafe S a M)).card=
      ∑ A∈(reciprocalMassFiber U w x).filter (rowGapSafe U),
        ((reciprocalMassFiber V w y).filter
          (fun B=> rowGapSafe V B∧crossDemand U V A⊆B∧a∈A∪B∧M∈A∪B)).card := by
  obtain ⟨A₀,hA₀⟩:=hx
  obtain ⟨B₀,hB₀⟩:=hy
  have hA₀U:A₀⊆U:=Finset.mem_powerset.mp (Finset.mem_filter.mp hA₀).1
  have hB₀V:B₀⊆V:=Finset.mem_powerset.mp (Finset.mem_filter.mp hB₀).1
  have hAx:∑ n∈A₀,w n=x:=(Finset.mem_filter.mp hA₀).2
  have hBy:∑ n∈B₀,w n=y:=(Finset.mem_filter.mp hB₀).2
  let T:=(reciprocalMassFiber (U∪V) w (x+y)).filter fun S=>gapSafe S a M
  let L:=(reciprocalMassFiber U w x).filter (rowGapSafe U)
  let R:=fun A:Finset ℕ=>(reciprocalMassFiber V w y).filter
      (fun B=>rowGapSafe V B∧crossDemand U V A⊆B∧a∈A∪B∧M∈A∪B)
  let P:=L.biUnion (fun A=> (R A).image (fun B=>(A,B)))
  let f:=fun S:Finset ℕ=>(S∩U,S∩V)
  have hpart (S:Finset ℕ) (hs:S⊆U∪V):S∩U∪S∩V=S:=by
    ext n
    constructor
    · simp only [Finset.mem_union,Finset.mem_inter];tauto
    · intro hn
      have h:=Finset.mem_union.mp (hs hn)
      simp only [Finset.mem_union,Finset.mem_inter]
      tauto
  have hf:T.image f=P:=by
    ext t
    constructor
    · intro ht
      obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp ht
      obtain ⟨hm,hgap⟩:=Finset.mem_filter.mp hS
      obtain ⟨hsub,hsum⟩:=Finset.mem_filter.mp hm
      have hs:=Finset.mem_powerset.mp hsub
      have hp:=hpart S hs
      have hg':gapSafe (S∩U∪S∩V) a M:=by rwa [hp]
      have hgl:= (row_gap_cross_demand_exact U V (S∩U) (S∩V) a M hd hcover Finset.inter_subset_right Finset.inter_subset_right).mp hg'
      have hsum':(∑ n∈S∩U,w n)+(∑ n∈S∩V,w n)=x+y:=by
        rw [←Finset.sum_union (hd.mono Finset.inter_subset_right Finset.inter_subset_right),hp];exact hsum
      have h1:∑ n∈S∩U,w n=x:=by
        apply (hr (S∩U) Finset.inter_subset_right A₀ hA₀U (S∩V) Finset.inter_subset_right B₀ hB₀V _).trans hAx
        rwa [hAx,hBy]
      have h2:∑ n∈S∩V,w n=y:=by linarith
      refine Finset.mem_biUnion.mpr ⟨S∩U,?_,?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,h1⟩,hgl.2.2.1⟩
      · exact Finset.mem_image.mpr ⟨S∩V,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,h2⟩,hgl.2.2.2.1,hgl.2.2.2.2,hgl.1,hgl.2.1⟩,rfl⟩
    · intro ht
      obtain ⟨A,hA,ht⟩:=Finset.mem_biUnion.mp ht
      obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp ht
      obtain ⟨hmA,hgapA⟩:=Finset.mem_filter.mp hA
      obtain ⟨hmB,hgapB,hdem,ha,hM⟩:=Finset.mem_filter.mp hB
      obtain ⟨hAU,hsA⟩:=Finset.mem_filter.mp hmA
      obtain ⟨hBV,hsB⟩:=Finset.mem_filter.mp hmB
      have hA':A⊆U:=Finset.mem_powerset.mp hAU
      have hB':B⊆V:=Finset.mem_powerset.mp hBV
      have hg:gapSafe (A∪B) a M:=(row_gap_cross_demand_exact U V A B a M hd hcover hA' hB').mpr ⟨ha,hM,hgapA,hgapB,hdem⟩
      have heU:(A∪B)∩U=A:=by
        ext n
        constructor
        · intro hn
          obtain ⟨h,hu⟩:=Finset.mem_inter.mp hn
          exact (Finset.mem_union.mp h).resolve_right (fun hb=>Finset.disjoint_left.mp hd hu (hB' hb))
        · intro hn
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hn,hA' hn⟩
      have heV:(A∪B)∩V=B:=by
        ext n
        constructor
        · intro hn
          obtain ⟨h,hv⟩:=Finset.mem_inter.mp hn
          exact (Finset.mem_union.mp h).resolve_left (fun ha=>Finset.disjoint_left.mp hd (hA' ha) hv)
        · intro hn
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hn,hB' hn⟩
      refine Finset.mem_image.mpr ⟨A∪B,?_,Prod.ext heU heV⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset_union hA' hB'),by rw [Finset.sum_union (hd.mono hA' hB'),hsA,hsB]⟩,hg⟩
  have hi:Set.InjOn f T:=by
    intro S hS Z hZ he
    have hSU:=Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
    have hZU:=Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hZ).1).1
    have h1:=congrArg Prod.fst he
    have h2:=congrArg Prod.snd he
    exact (hpart S hSU).symm.trans ((congrArg₂ (·∪·) h1 h2).trans (hpart Z hZU))
  have hdis:(↑L:Set (Finset ℕ)).PairwiseDisjoint (fun A=>(R A).image fun B=>(A,B)):=by
    intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨C,hC,he⟩:=Finset.mem_image.mp ht
    obtain ⟨D,hD,he'⟩:=Finset.mem_image.mp ht'
    exact hne (congrArg Prod.fst (he.trans he'.symm))
  change T.card = ∑ A∈L,(R A).card
  rw [←Finset.card_image_of_injOn hi,hf]
  dsimp [P]
  rw [Finset.card_biUnion hdis]
  apply Finset.sum_congr rfl
  intro A hA
  exact Finset.card_image_of_injective _ (fun B C h=>congrArg Prod.snd h)
#print axioms exact_cross_fiber_count
end
end Erdos287
