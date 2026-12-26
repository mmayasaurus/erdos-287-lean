import HoleInterpolation
import ForbiddenParityPhases
open scoped BigOperators
namespace HoleInterpolation
/-- At most one internal parity junction: any adjacent selected pair
strictly between the first and last holes forces the unique split point. -/
theorem internal_unit_unique (a h s k : ℕ) (hk : k≤h)
    (i : ℕ) (hiL : a+1+s ≤ i) (hiR : i+1 ≤ a+2*h+s-1)
    (hmiss1 : i∉block a h s k) (hmiss2 : i+1∉block a h s k) :
    i=a+2*(h-k)+s := by
  by_cases he : i%2=(a+1+s)%2
  · have hrepr : ∃ j : Fin h, i=a+2*j.val+1+s := by
      let j := (i-(a+1+s))/2
      have hj : j < h := by dsimp [j]; omega
      exact ⟨⟨j,hj⟩,by dsimp [j];omega⟩
    obtain ⟨j,hj⟩ := hrepr
    have h1 : ¬j.val < h-k := by
      intro h
      apply hmiss1
      apply Finset.mem_image.mpr
      exact ⟨j,Finset.mem_univ _,by simp [pos,not_le_of_gt h,hj]⟩
    have h2 : ¬h-k≤j.val := by
      intro h
      apply hmiss2
      apply Finset.mem_image.mpr
      exact ⟨j,Finset.mem_univ _,by simp [pos,h,hj]⟩
    omega
  · have hrepr : ∃ j : Fin h, i+1=a+2*j.val+1+s := by
      let j := (i+1-(a+1+s))/2
      have hj : j < h := by dsimp [j]; omega
      exact ⟨⟨j,hj⟩,by dsimp [j];omega⟩
    obtain ⟨j,hj⟩ := hrepr
    have h1 : h-k≤j.val := by
      by_contra hn
      apply hmiss2
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simp [pos,hn,←hj]⟩
    have h2 : j.val≤h-k := by
      by_contra hn
      have hj0 : 0<j.val := by omega
      let z : Fin h := ⟨j.val-1,by omega⟩
      have hz : h-k≤z.val := by dsimp [z];omega
      apply hmiss1
      refine Finset.mem_image.mpr ⟨z,Finset.mem_univ _,?_⟩
      simp [pos,hz,z]
      omega
    omega
#print axioms internal_unit_unique
end HoleInterpolation

namespace HoleInterpolation
/-- Two disjoint internal blocks with opposite-parity omissions cannot
both occur in a single interpolation phase. -/
theorem internal_phase_excluded (a h s k u v x y : ℕ) (hk : k≤h)
    (hu : a+1+s≤u) (hv : v≤a+2*h+s-1)
    (hx : a+1+s≤x) (hy : y≤a+2*h+s-1)
    (huv : u < v) (hxy : x < y) (hdis : v≤x)
    (hpar : (v-u)%2=1) (hpar' : (y-x)%2=1)
    (h1 : u∈block a h s k) (h2 : v∈block a h s k)
    (h3 : x∈block a h s k) (h4 : y∈block a h s k) : False := by
  classical
  let S := (Finset.Icc u y)\block a h s k
  have hgap : ∀ i,u ≤ i → i < y → i∈S ∨ i+1∈S := by
    intro i hi hj
    by_cases hb : i∈block a h s k
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,block_no_adjacent _ _ _ _ _ hb⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi,by omega⟩,hb⟩)
  have hnot (i : ℕ) (hi : i∈block a h s k) : i∉S := fun hs=>(Finset.mem_sdiff.mp hs).2 hi
  obtain ⟨i,hiL,hiR,hi1,hi2⟩ := opposite_holes_force_unit S u v
    (fun i hi hj=>hgap i hi (by omega)) (hnot u h1) (hnot v h2) hpar
  obtain ⟨j,hjL,hjR,hj1,hj2⟩ := opposite_holes_force_unit S x y
    (fun i hi hj=>hgap i (by omega) hj) (hnot x h3) (hnot y h4) hpar'
  have ei := internal_unit_unique a h s k hk i (by omega) (by omega)
    (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp hi2).2
  have ej := internal_unit_unique a h s k hk j (by omega) (by omega)
    (Finset.mem_sdiff.mp hj1).2 (Finset.mem_sdiff.mp hj2).2
  omega
#print axioms internal_phase_excluded
end HoleInterpolation
