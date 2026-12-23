module
public import TripleHeight
@[expose] public section
namespace Erdos287
/-- A progression of fixed step has a stronger height certificate:
gcd(n-d,n)=gcd(n,n+d)=gcd(n,d), and gcd(n-d,n+d)≤2d.
Consequently the full reciprocal denominator is at least the product
of the three sites divided by 4d^6. -/
theorem progression_reduced_height (a d : ℕ) (ha : 0<a) (hd : 0<d) :
    a*(a+d)*(a+2*d) ≤ (4*d^6)*(unitSum [a,a+d,a+2*d]).den := by
  have h1 : Nat.gcd a (a+d)≤d := common_divisor_le_span a (a+d) _ d (by omega) (by omega)
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have h2 : Nat.gcd a (a+2*d)≤2*d := common_divisor_le_span a (a+2*d) _ (2*d) (by omega) (by omega)
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have h3 : Nat.gcd (a+d) (a+2*d)≤d := common_divisor_le_span (a+d) (a+2*d) _ d (by omega) (by omega)
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hp := Nat.pow_le_pow_left hg 2
  have he : (d*(2*d)*d)^2=4*d^6 := by ring
  rw [he] at hp
  exact (triple_reduced_height a (a+d) (a+2*d) ha (by omega) (by omega)).trans
    (Nat.mul_le_mul_right _ hp)

#print axioms progression_reduced_height
end Erdos287
