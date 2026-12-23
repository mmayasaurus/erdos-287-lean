module
public import ListCancelBound
public import APResultantHeight
@[expose] public section
namespace Erdos287
/-- Any bounded-gcd block within an exact unit sum forces the
complement to have an LCM at least its product divided by its
maximum possible cancellation factor. -/
theorem list_reduced_height_transport (D L : ℕ) (xs ys : List ℕ)
    (hD : 0<D) (hpos : ∀ a∈xs, 0<a)
    (h : xs.Pairwise (fun a b => Nat.gcd a b≤D))
    (hL : 0<L) (hy : ∀ d∈ys,0<d ∧ d∣L)
    (he : unitSum (xs++ys)=1) :
    denom xs ≤ D^((xs.length-1)*xs.length)*L := by
  have hd : (unitSum xs).den∣L := by
    rw [split_reduced_den_equal xs ys he]
    exact reduced_den_divides_common_multiple ys L hL
      (fun d hd => (hy d hd).1) (fun d hd => (hy d hd).2)
  exact (list_reduced_height D xs hD hpos h).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hL hd))

theorem AP_resultant_height_transport (n d L : ℕ) (ys : List ℕ)
    (hnd : d<n) (hd : 0<d)
    (hL : 0<L) (hy : ∀ q∈ys,0<q ∧ q∣L)
    (he : unitSum ([n-d,n,n+d]++ys)=1) :
    (n-d)*n*(n+d) ≤ 2*d^4*L := by
  have hdiv : (unitSum [n-d,n,n+d]).den∣L := by
    rw [split_reduced_den_equal [n-d,n,n+d] ys he]
    exact reduced_den_divides_common_multiple ys L hL
      (fun q hq => (hy q hq).1) (fun q hq => (hy q hq).2)
  exact (AP_resultant_reduced_height n d hnd hd).trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hL hdiv))

#print axioms list_reduced_height_transport
#print axioms AP_resultant_height_transport
end Erdos287
