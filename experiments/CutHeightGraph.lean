module
public import ListCancelBound
public import CellHeightCore
@[expose] public section
namespace Erdos287
/-- The gcd of a block's reduced denominator with the lcm of
all exterior block denominators divides the product of pairwise
gcds. If the block must be cancelled by the exterior, its reduced
denominator itself divides this product. -/
theorem block_transport_pairwise (R : ℕ) (B : List ℕ)
    (h : R ∣ B.foldr Nat.lcm 1) :
    R ∣ (B.map (Nat.gcd R)).prod := by
  have hg := gcd_lcm_list_bound R B
  rwa [Nat.gcd_eq_left h] at hg

/-- If the total sum is one, the complement must supply the
block's reduced denominator, even when supplied as many covers.
The resulting pairwise transport condition uses all cross-block
gcds rather than the total exterior LCM. -/
theorem block_height_pairwise (D : ℕ) (xs ys : List ℕ) (B : List ℕ)
    (hD : 0<D) (hpos : ∀ a∈xs,0<a)
    (hp : xs.Pairwise (fun a b => Nat.gcd a b≤D))
    (hB : 0<B.foldr Nat.lcm 1)
    (hy : ∀ d∈ys,0<d ∧ d∣ B.foldr Nat.lcm 1)
    (he : unitSum (xs++ys)=1) :
    denom xs ≤ D^((xs.length-1)*xs.length) *
      (B.map (Nat.gcd (unitSum xs).den)).prod := by
  have hdiv : (unitSum xs).den ∣ B.foldr Nat.lcm 1 := by
    rw [split_reduced_den_equal xs ys he]
    exact reduced_den_divides_common_multiple ys _ hB
      (fun d hd => (hy d hd).1) (fun d hd => (hy d hd).2)
  have ht := block_transport_pairwise _ B hdiv
  have hG (L : List ℕ) (R : ℕ) (hR : 0<R) : 0<(L.map (Nat.gcd R)).prod := by
    induction L with
    | nil => simp
    | cons b L ih =>
      simp only [List.map_cons,List.prod_cons]
      exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hR) ih
  have hposg := hG B (unitSum xs).den (Nat.pos_of_ne_zero (unitSum xs).den_nz)
  exact (list_reduced_height D xs hD hpos hp).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hposg ht))

#print axioms block_transport_pairwise
#print axioms block_height_pairwise
end Erdos287
