import ChenGlobalLogFiberStrip
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- All local gap predicates depending separately on the two rows
can be imposed before forming their product, while the true global
gap requirement can only reduce the count. -/
theorem reciprocal_mass_local_filter_factor (U V:Finset ℕ) (w:ℕ→ℚ) (x y:ℚ)
    (hd:Disjoint U V)
    (hr:∀ A⊆U,∀ B⊆U,∀ C⊆V,∀ D⊆V,
      (∑ n∈A,w n)+(∑ n∈C,w n)=(∑ n∈B,w n)+(∑ n∈D,w n) →
        (∑ n∈A,w n)=(∑ n∈B,w n))
    (hx:(reciprocalMassFiber U w x).Nonempty) (hy:(reciprocalMassFiber V w y).Nonempty)
    (P Q:Finset ℕ→Prop) [DecidablePred P] [DecidablePred Q]:
    ((reciprocalMassFiber (U∪V) w (x+y)).filter (fun S=>P (S∩U)∧Q (S∩V))).card=
      ((reciprocalMassFiber U w x).filter P).card*((reciprocalMassFiber V w y).filter Q).card := by
  obtain ⟨A,hA⟩:=hx
  obtain ⟨B,hB⟩:=hy
  have hAU:A⊆U:=Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hBV:B⊆V:=Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
  have hAx:∑ n∈A,w n=x:=(Finset.mem_filter.mp hA).2
  have hBy:∑ n∈B,w n=y:=(Finset.mem_filter.mp hB).2
  let f:Finset ℕ→Finset ℕ×Finset ℕ:=fun S=>(S∩U,S∩V)
  let T:=(reciprocalMassFiber (U∪V) w (x+y)).filter (fun S=>P (S∩U)∧Q (S∩V))
  let R:=((reciprocalMassFiber U w x).filter P)×ˢ((reciprocalMassFiber V w y).filter Q)
  have hpart (S:Finset ℕ) (hs:S⊆U∪V):S∩U∪S∩V=S:=by
    ext n
    constructor
    · simp only [Finset.mem_union,Finset.mem_inter];tauto
    · intro hn
      have h:=Finset.mem_union.mp (hs hn)
      simp only [Finset.mem_union,Finset.mem_inter]
      tauto
  have hf:T.image f=R:=by
    ext t
    constructor
    · intro ht
      obtain ⟨S,hs,rfl⟩:=Finset.mem_image.mp ht
      obtain ⟨hm,hpred⟩:=Finset.mem_filter.mp hs
      obtain ⟨hsub,hsum⟩:=Finset.mem_filter.mp hm
      have hS:=Finset.mem_powerset.mp hsub
      have hsum':(∑ n∈S∩U,w n)+(∑ n∈S∩V,w n)=x+y:=by
        rw [←Finset.sum_union (hd.mono Finset.inter_subset_right Finset.inter_subset_right),hpart S hS]
        exact hsum
      have h1:∑ n∈S∩U,w n=x:=by
        apply (hr (S∩U) Finset.inter_subset_right A hAU (S∩V) Finset.inter_subset_right B hBV _).trans hAx
        rwa [hAx,hBy]
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,h1⟩,hpred.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,by linarith⟩,hpred.2⟩⟩
    · intro ht
      obtain ⟨hC,hD⟩:=Finset.mem_product.mp ht
      obtain ⟨hmC,hPC⟩:=Finset.mem_filter.mp hC
      obtain ⟨hmD,hQD⟩:=Finset.mem_filter.mp hD
      obtain ⟨hc,hsC⟩:=Finset.mem_filter.mp hmC
      obtain ⟨hdd,hsD⟩:=Finset.mem_filter.mp hmD
      have hCU:=Finset.mem_powerset.mp hc
      have hDV:=Finset.mem_powerset.mp hdd
      have hu:(t.1∪t.2)∩U=t.1:=by
        ext n
        constructor
        · intro hn
          obtain ⟨hn,hu⟩:=Finset.mem_inter.mp hn
          exact (Finset.mem_union.mp hn).resolve_right (fun h=>Finset.disjoint_left.mp hd hu (hDV h))
        · intro hn
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hn,hCU hn⟩
      have hv:(t.1∪t.2)∩V=t.2:=by
        ext n
        constructor
        · intro hn
          obtain ⟨hn,hv⟩:=Finset.mem_inter.mp hn
          exact (Finset.mem_union.mp hn).resolve_left (fun h=>Finset.disjoint_left.mp hd (hCU h) hv)
        · intro hn
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hn,hDV hn⟩
      refine Finset.mem_image.mpr ⟨t.1∪t.2,?_,Prod.ext hu hv⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset_union hCU hDV),?_⟩,?_⟩
      · rw [Finset.sum_union (hd.mono hCU hDV),hsC,hsD]
      · rw [hu,hv]
        exact ⟨hPC,hQD⟩
  have hi:Set.InjOn f T:=by
    intro S hS Z hZ he
    have hSU:=Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
    have hZU:=Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hZ).1).1
    have h1:=congrArg Prod.fst he
    have h2:=congrArg Prod.snd he
    exact (hpart S hSU).symm.trans ((congrArg₂ (·∪·) h1 h2).trans (hpart Z hZU))
  rw [←Finset.card_image_of_injOn hi,hf,Finset.card_product]
#print axioms reciprocal_mass_local_filter_factor
end
end Erdos287
