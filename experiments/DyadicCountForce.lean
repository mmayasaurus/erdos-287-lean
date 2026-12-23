module
public import DyadicCountIdentity
@[expose] public section
namespace Erdos287
open Finset
/-- When all child counts are nonnegative, one positive additional
child term forces the actual anchored parent count to be positive. -/
theorem count_chain_forces_target {G : Type*} [AddCommGroup G]
    (k : ℕ) (h : ℕ→G) (f : G→ℤ) (g : ℕ→G→ℤ) (x : G)
    (hstep : ∀ i<k,h (i+1)=h i+h i)
    (hrec : ∀ i<k,∀ y,f y=g i y+g i (y-h i))
    (hend : f (x-h k)=f (x-h 0))
    (hn : ∀ i<k,∀ y,0≤g i y)
    (i : ℕ) (hi : i<k) (hpos : 0<g i (x-h i-h i-h i)) :
    0<f x := by
  have he := offset_chain_count_identity k h f g x hstep hrec hend
  have hs : 0<∑ j∈range k,(g j x+g j (x-h j-h j-h j)) := by
    apply sum_pos'
    · intro j hj
      exact add_nonneg (hn j (mem_range.mp hj) x) (hn j (mem_range.mp hj) _)
    · exact ⟨i,mem_range.mpr hi,by have :=hn i hi x;omega⟩
  rw [←he] at hs
  by_contra hn'
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤(k:ℤ)) (le_of_not_gt hn'))) hs
#print axioms count_chain_forces_target
end Erdos287
