import ReciprocalEntropySplit
open scoped BigOperators
namespace Erdos287

/-- Exact product decomposition when differences of aggregate sums
cannot cancel across two disjoint rows. This supplies the finite
counting identity in Chen's recursive entropy approach. -/
theorem subset_values_factor (U V:Finset ℕ) (w:ℕ→ℚ)
    (hd:Disjoint U V)
    (hr:∀ A⊆U,∀ B⊆U,∀ C⊆V,∀ D⊆V,
      (∑ n∈A,w n)+(∑ n∈C,w n)=(∑ n∈B,w n)+(∑ n∈D,w n) →
        (∑ n∈A,w n)=(∑ n∈B,w n)) :
    (subsetValues (U∪V) w).card=(subsetValues U w).card*(subsetValues V w).card := by
  classical
  let X:=subsetValues U w
  let Y:=subsetValues V w
  let f:ℚ×ℚ→ℚ:=fun t=>t.1+t.2
  have he:subsetValues (U∪V) w=(X.product Y).image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hz
      have hSU:=Finset.mem_powerset.mp hS
      have hpart:S∩U ∪ S∩V=S:=by
        ext n
        constructor
        · simp only [Finset.mem_union,Finset.mem_inter]; tauto
        · intro hn
          have h:=Finset.mem_union.mp (hSU hn)
          simp only [Finset.mem_union,Finset.mem_inter]
          tauto
      have hdist:Disjoint (S∩U) (S∩V):=Finset.disjoint_left.mpr (fun n h1 h2=>Finset.disjoint_left.mp hd (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2)
      refine Finset.mem_image.mpr ⟨(∑ n∈S∩U,w n,∑ n∈S∩V,w n),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
      · exact Finset.mem_image.mpr ⟨S∩U,Finset.mem_powerset.mpr Finset.inter_subset_right,rfl⟩
      · exact Finset.mem_image.mpr ⟨S∩V,Finset.mem_powerset.mpr Finset.inter_subset_right,rfl⟩
      · dsimp [f]; rw [←Finset.sum_union hdist,hpart]
    · intro hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨hx,hy⟩:=Finset.mem_product.mp hxy
      obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp hy
      have hAU:=Finset.mem_powerset.mp hA
      have hBV:=Finset.mem_powerset.mp hB
      have hAB:Disjoint A B:=hd.mono hAU hBV
      exact Finset.mem_image.mpr ⟨A∪B,Finset.mem_powerset.mpr (Finset.union_subset_union hAU hBV),by simp [f,Finset.sum_union hAB]⟩
  have hinj:Set.InjOn f (X.product Y) := by
    rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' hf
    obtain ⟨hx,hy⟩:=Finset.mem_product.mp hxy
    obtain ⟨hx',hy'⟩:=Finset.mem_product.mp hxy'
    obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨C,hC,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp hx'
    obtain ⟨D,hD,rfl⟩:=Finset.mem_image.mp hy'
    have hh:=hr A (Finset.mem_powerset.mp hA) B (Finset.mem_powerset.mp hB) C (Finset.mem_powerset.mp hC) D (Finset.mem_powerset.mp hD) hf
    change (∑ n∈A,w n)+(∑ n∈C,w n)=(∑ n∈B,w n)+(∑ n∈D,w n) at hf
    exact Prod.ext hh (by linarith)
  rw [he,Finset.card_image_of_injOn hinj]
  simp [X,Y,Finset.card_product]

/-- Removing a strictly positive site strictly reduces the number
of distinct values: the maximum of the larger set is newly attainable. -/
theorem subset_values_strict_insert (U:Finset ℕ) (w:ℕ→ℚ) (n:ℕ)
    (hn:n∉U) (hw:∀ i∈U,0≤w i) (hpos:0<w n) :
    (subsetValues U w).card < (subsetValues (insert n U) w).card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro z hz
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨S,Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hS).trans (Finset.subset_insert _ _)),rfl⟩
  · intro he
    have hm: (∑ i∈insert n U,w i)∈subsetValues (insert n U) w:=Finset.mem_image.mpr ⟨insert n U,by simp,rfl⟩
    rw [←he] at hm
    obtain ⟨S,hS,hs⟩:=Finset.mem_image.mp hm
    have hh:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp hS) (fun i hi _=>hw i hi)
    rw [hs,Finset.sum_insert hn] at hh
    linarith

#print axioms subset_values_factor
#print axioms subset_values_strict_insert
end Erdos287
