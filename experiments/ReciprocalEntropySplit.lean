import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- The set of distinct sums is an image, so collisions can only help
    an upper bound. Split denominator sites into a small-prime part
    and a set of exceptional sites. -/
noncomputable def subsetValues (U : Finset ℕ) (w : ℕ → ℚ) : Finset ℚ :=
  U.powerset.image (fun S=>∑ n∈S,w n)

theorem subset_values_split (U V : Finset ℕ) (w : ℕ → ℚ) :
    (subsetValues U w).card ≤ (subsetValues (U∩V) w).card * 2^(U\V).card := by
  classical
  let A := subsetValues (U∩V) w
  let B := (U\V).powerset
  let f : ℚ × Finset ℕ → ℚ := fun x=>x.1+∑ n∈x.2,w n
  have hsub : subsetValues U w ⊆ (A.product B).image f := by
    intro x hx
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hx
    have hSU := Finset.mem_powerset.mp hS
    have hI : S∩V⊆U∩V := by
      intro n hn
      obtain ⟨hnS,hnV⟩ := Finset.mem_inter.mp hn
      exact Finset.mem_inter.mpr ⟨hSU hnS,hnV⟩
    have hD : S\V⊆U\V := by
      intro n hn
      obtain ⟨hnS,hnV⟩ := Finset.mem_sdiff.mp hn
      exact Finset.mem_sdiff.mpr ⟨hSU hnS,hnV⟩
    refine Finset.mem_image.mpr ⟨(∑ n∈S∩V,w n,S\V),Finset.mem_product.mpr ⟨?_,Finset.mem_powerset.mpr hD⟩,?_⟩
    · exact Finset.mem_image.mpr ⟨S∩V,Finset.mem_powerset.mpr hI,rfl⟩
    · dsimp [f]
      have hd : Disjoint (S∩V) (S\V) := Finset.disjoint_left.mpr (by
        intro n hn hn'
        exact (Finset.mem_sdiff.mp hn').2 (Finset.mem_inter.mp hn).2)
      rw [←Finset.sum_union hd]
      congr 1
      ext n
      simp
  calc
    _ ≤ ((A.product B).image f).card := Finset.card_le_card hsub
    _ ≤ (A.product B).card := Finset.card_image_le
    _ = _ := by simp [A,B,Finset.card_powerset]

/-- Smooth denominators on a common reciprocal grid carry at most
    B+1 distinct attainable sums; B is any verified upper bound
    on the cleared total mass. -/
theorem reciprocal_grid_subset_values (U : Finset ℕ) (D B : ℕ)
    (hD : 0<D) (hd : ∀ n∈U,0<n ∧ n∣D)
    (hB : ∑ n∈U,D/n ≤ B) :
    (subsetValues U (fun n=>(1:ℚ)/n)).card ≤ B+1 := by
  classical
  let f : ℕ → ℚ := fun j=>(j:ℚ)/D
  have hsub : subsetValues U (fun n=>(1:ℚ)/n) ⊆ (Finset.range (B+1)).image f := by
    intro x hx
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hx
    have hSU := Finset.mem_powerset.mp hS
    let j := ∑ n∈S,D/n
    have hj : j≤B := (Finset.sum_le_sum_of_subset hSU).trans hB
    refine Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),?_⟩
    dsimp [f,j]
    rw [Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hnpos,hnd⟩ := hd n (hSU hn)
    have hq : ((D/n:ℕ):ℚ)*(n:ℚ)=D := by exact_mod_cast Nat.div_mul_cancel hnd
    apply (div_eq_div_iff (by exact_mod_cast hD.ne' : (D:ℚ)≠0) (by exact_mod_cast hnpos.ne' : (n:ℚ)≠0)).2
    simpa using hq
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem reciprocal_entropy_split (U V : Finset ℕ) (D B : ℕ)
    (hD : 0<D) (hd : ∀ n∈U∩V,0<n ∧ n∣D)
    (hB : ∑ n∈U∩V,D/n ≤ B) :
    (subsetValues U (fun n=>(1:ℚ)/n)).card ≤ (B+1)*2^(U\V).card := by
  exact (subset_values_split U V _).trans (Nat.mul_le_mul_right _ (reciprocal_grid_subset_values _ D B hD hd hB))

#print axioms subset_values_split
#print axioms reciprocal_grid_subset_values
#print axioms reciprocal_entropy_split
end Erdos287
