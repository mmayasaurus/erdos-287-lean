import GapWordListTransfer
import MinCountPairCollapse
open scoped BigOperators
namespace Erdos287

/-- The common affine congruence of individual segment alternatives
survives independent summation, even when different segments have
different fixed term counts and endpoints. -/
theorem global_segment_count_affine {I:Type*} [DecidableEq I]
    (J : Finset I) (a b : I→ℕ) (xs ys : I→List ℕ) (w : ℕ→ℤ) (g : ℤ)
    (hx : ∀ i∈J,smallGaps (a i::xs i)) (hy : ∀ i∈J,smallGaps (a i::ys i))
    (hl : ∀ i∈J,(xs i).length=(ys i).length)
    (hxb : ∀ i∈J,(a i::xs i).getLast (by simp)=b i)
    (hyb : ∀ i∈J,(a i::ys i).getLast (by simp)=b i)
    (hs : ∀ i∈J,∀ d,a i+1≤d→d+1<b i→w d ≡ w (d+1) [ZMOD g]) :
    (∑ i∈J,((xs i).map w).sum) ≡
      (∑ i∈J,((ys i).map w).sum) [ZMOD g] := by
  apply Int.ModEq.sum
  intro i hi
  exact same_count_gap_affine w g (a i) (b i) (xs i) (ys i)
    (hx i hi) (hy i hi) (hl i hi) (hxb i hi) (hyb i hi) (hs i hi)

/-- Where adjacent switch generators are available, their modulus
is already the ordinary interior-weight modulus. If total slack is
less than the next feasible mass increment, even-width minimal
segments can instead be treated as fixed exact mass. -/
theorem even_min_segment_weight (a k : ℕ) (ys : List ℕ)
    (hlen : ys.length=k) (hg : smallGaps (a::ys))
    (hend : (a::ys).getLast (by simp)=a+2*k)
    (w : ℕ→ℤ) :
    (∑ i : Fin (a::ys).length,w ((a::ys)[i.val])) =
       ∑ i : Fin (a::ys).length,w (a+2*i.val) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [even_min_count_index a k ys hlen hg hend i]

#print axioms global_segment_count_affine
#print axioms even_min_segment_weight
end Erdos287
