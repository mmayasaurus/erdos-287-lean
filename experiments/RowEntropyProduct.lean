import TerminalEntropyFactor
open scoped BigOperators
namespace Erdos287

/-- Distinct sums from a union are bounded by the product of
distinct-sum counts, even without disjointness. -/
theorem subset_values_union_bound (U V:Finset ℕ) (w:ℕ→ℚ) :
    (subsetValues (U∪V) w).card≤(subsetValues U w).card*(subsetValues V w).card := by
  classical
  let X:=subsetValues U w
  let Y:=subsetValues V w
  let f:ℚ×ℚ→ℚ:=fun t=>t.1+t.2
  have hsub:subsetValues (U∪V) w⊆(X.product Y).image f := by
    intro z hz
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hz
    have hSU:=Finset.mem_powerset.mp hS
    have hA:S∩U⊆U:=Finset.inter_subset_right
    have hB:S\U⊆V:=by
      intro n hn
      have hh:=hSU (Finset.mem_sdiff.mp hn).1
      exact (Finset.mem_union.mp hh).resolve_left (Finset.mem_sdiff.mp hn).2
    have hdis:Disjoint (S∩U) (S\U):=by
      apply Finset.disjoint_left.mpr
      intro n hn hm
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_inter.mp hn).2
    have hpart:S∩U ∪ S\U=S:=by ext n; simp
    refine Finset.mem_image.mpr ⟨(∑ n∈S∩U,w n,∑ n∈S\U,w n),?_,?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_,Finset.mem_powerset.mpr hA,rfl⟩,
          Finset.mem_image.mpr ⟨_,Finset.mem_powerset.mpr hB,rfl⟩⟩
    · dsimp [f]; rw [←Finset.sum_union hdis,hpart]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [X,Y]))

/-- Any collection of groups may be used for a recursive entropy
upper bound, including the smooth reservoir and terminal cofactor rows.
Each factor is its actual distinct-sum count. -/
theorem subset_values_group_product (P:Finset ℕ) (J:ℕ→Finset ℕ)
    (w:ℕ→ℚ) :
    (subsetValues (P.biUnion J) w).card≤∏ p∈P,(subsetValues (J p) w).card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [subsetValues]
  | @insert p P hp ih =>
    rw [Finset.biUnion_insert,Finset.prod_insert hp]
    exact (subset_values_union_bound (J p) (P.biUnion J) w).trans (Nat.mul_le_mul_left _ ih)

#print axioms subset_values_union_bound
#print axioms subset_values_group_product
end Erdos287

namespace Erdos287
/-- Multiplication of every denominator by a fixed positive factor
preserves distinct-sum counts. This identifies prime-row factors
with actual cofactor bands rather than full prefixes. -/
theorem scaled_pool_entropy (J:Finset ℕ) (p:ℕ) (hp:0<p) :
    (subsetValues (J.image (fun n=>p*n)) (fun n=>(1:ℚ)/n)).card =
      (subsetValues J (fun n=>(1:ℚ)/n)).card := by
  classical
  let f:ℕ→ℕ := fun n=>p*n
  let g:ℚ→ℚ := fun x=>x/(p:ℚ)
  have hpq:(p:ℚ)≠0:=by exact_mod_cast hp.ne'
  have hinj:Function.Injective f := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hp hab
  have hs (A:Finset ℕ) :
      (∑ n∈A.image f,(1:ℚ)/n)=g (∑ n∈A,(1:ℚ)/n) := by
    rw [Finset.sum_image (fun a ha b hb h=>hinj h)]
    unfold g
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    simp [f,Nat.cast_mul,div_mul_eq_div_div,div_eq_mul_inv,mul_comm]
  have he : subsetValues (J.image f) (fun n=>(1:ℚ)/n)=
      (subsetValues J (fun n=>(1:ℚ)/n)).image g := by
    ext z
    constructor
    · intro hz
      obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hz
      let B:=J.filter (fun n=>f n∈A)
      have hBA:B.image f=A:=by
        ext n; constructor
        · intro hn
          obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hn
          exact (Finset.mem_filter.mp hx).2
        · intro hn
          obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ((Finset.mem_powerset.mp hA) hn)
          exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hn⟩,rfl⟩
      rw [←hBA,hs]
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨B,Finset.mem_powerset.mpr (Finset.filter_subset _ _),rfl⟩,rfl⟩
    · intro hz
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨B.image f,Finset.mem_powerset.mpr (Finset.image_mono f (Finset.mem_powerset.mp hB)),hs B⟩
  change (subsetValues (J.image f) (fun n=>(1:ℚ)/n)).card=_
  rw [he,Finset.card_image_of_injOn]
  intro a ha b hb hab
  exact (div_left_inj₀ hpq).mp hab

#print axioms scaled_pool_entropy
end Erdos287

namespace Erdos287
/-- Finite band-recursive upper estimate. Every nonsmooth denominator
lies in a scaled cofactor pool, and the smooth part lies on a common
grid of height B. No asymptotic density assumption is needed. -/
theorem band_row_entropy (S V P:Finset ℕ) (J:ℕ→Finset ℕ)
    (D B:ℕ) (hD:0<D) (hV:∀ n∈V,0<n ∧ n∣D)
    (hB:∑ n∈V,D/n≤B) (hp:∀ p∈P,0<p)
    (hcover:S=V∪P.biUnion (fun p=>(J p).image (fun n=>p*n))) :
    (subsetValues S (fun n=>(1:ℚ)/n)).card≤
      (B+1)*∏ p∈P,(subsetValues (J p) (fun n=>(1:ℚ)/n)).card := by
  rw [hcover]
  refine (subset_values_union_bound _ _ _).trans (Nat.mul_le_mul
    (reciprocal_grid_subset_values V D B hD hV hB) ?_)
  refine (subset_values_group_product P (fun p=>(J p).image (fun n=>p*n)) _).trans ?_
  apply Finset.prod_le_prod'
  intro p hp'
  rw [scaled_pool_entropy (J p) p (hp p hp')]
#print axioms band_row_entropy
end Erdos287
