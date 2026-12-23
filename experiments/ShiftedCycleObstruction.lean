module
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Prime.Basic
@[expose] public section
namespace Erdos287

/-- Three directed adjacency certificates in a cycle impose a small
integer multiple of the first prime. No primality is required. -/
theorem directed_triangle_height (a b c d e f p q r : ℕ)
    (h₁ : b*q=a*p+1) (h₂ : d*r=c*q+1) (h₃ : f*p=e*r+1)
    (hp : 0<p) (hb : 0<b) (hd : 0<d) :
    p ≤ c*e+b*e+b*d := by
  have H : (b*d*f)*p=(a*c*e)*p+(c*e+b*e+b*d) := by
    calc
      (b*d*f)*p = b*d*(f*p) := by ring
      _ = b*d*(e*r+1) := by rw [h₃]
      _ = b*e*(d*r)+b*d := by ring
      _ = b*e*(c*q+1)+b*d := by rw [h₂]
      _ = c*e*(b*q)+b*e+b*d := by ring
      _ = c*e*(a*p+1)+b*e+b*d := by rw [h₁]
      _ = _ := by ring
  have hpos : 0<c*e+b*e+b*d := by positivity
  have hlt : a*c*e < b*d*f := by
    by_contra h
    have hle := Nat.mul_le_mul_right p (Nat.le_of_not_gt h)
    omega
  have hle : (a*c*e+1)*p ≤ (b*d*f)*p :=
    Nat.mul_le_mul_right p hlt
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

theorem directed_triangle_cofactor_bound (a b c d e f p q r B : ℕ)
    (h₁ : b*q=a*p+1) (h₂ : d*r=c*q+1) (h₃ : f*p=e*r+1)
    (hp : 0<p) (hb : 0<b) (hd : 0<d)
    (hbB : b≤B) (hcB : c≤B) (hdB : d≤B) (heB : e≤B) :
    p≤3*B^2 := by
  have h := directed_triangle_height a b c d e f p q r h₁ h₂ h₃ hp hb hd
  have hce := Nat.mul_le_mul hcB heB
  have hbe := Nat.mul_le_mul hbB heB
  have hbd := Nat.mul_le_mul hbB hdB
  nlinarith

#print axioms directed_triangle_cofactor_bound
end Erdos287

namespace Erdos287
/-- General signed triangle identity: a cycle of neighboring multiples
has either balanced cofactor products or forces a bounded prime.
The signs distinguish the two orientations on each edge. -/
theorem signed_triangle_balance (a b c d e f p q r x y z B : ℤ)
    (h₁ : b*q=a*p+x) (h₂ : d*r=c*q+y) (h₃ : f*p=e*r+z)
    (hx : |x|≤1) (hy : |y|≤1) (hz : |z|≤1)
    (hb : |b|≤B) (hc : |c|≤B) (hd : |d|≤B) (he : |e|≤B)
    (hB : 0≤B) (hp : 3*B^2<p) :
    b*d*f=a*c*e := by
  have H : (b*d*f-a*c*e)*p=c*e*x+b*e*y+b*d*z := by
    calc
      (b*d*f-a*c*e)*p = b*d*(f*p)-a*c*e*p := by ring
      _ = b*d*(e*r+z)-a*c*e*p := by rw [h₃]
      _ = b*e*(d*r)+b*d*z-a*c*e*p := by ring
      _ = b*e*(c*q+y)+b*d*z-a*c*e*p := by rw [h₂]
      _ = c*e*(b*q)+b*e*y+b*d*z-a*c*e*p := by ring
      _ = c*e*(a*p+x)+b*e*y+b*d*z-a*c*e*p := by rw [h₁]
      _ = _ := by ring
  have T1 : |c*e*x|≤B^2 := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul hc he (abs_nonneg _) hB
    have h' := mul_le_mul h hx (abs_nonneg _) (mul_nonneg hB hB)
    nlinarith
  have T2 : |b*e*y|≤B^2 := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul hb he (abs_nonneg _) hB
    have h' := mul_le_mul h hy (abs_nonneg _) (mul_nonneg hB hB)
    nlinarith
  have T3 : |b*d*z|≤B^2 := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul hb hd (abs_nonneg _) hB
    have h' := mul_le_mul h hz (abs_nonneg _) (mul_nonneg hB hB)
    nlinarith
  have Habs : |(b*d*f-a*c*e)*p|≤3*B^2 := by
    rw [H]
    have h := abs_add_le (c*e*x+b*e*y) (b*d*z)
    have h' := abs_add_le (c*e*x) (b*e*y)
    linarith
  by_contra hn
  have hne : b*d*f-a*c*e≠0 := sub_ne_zero.mpr hn
  have h1 : 1≤|b*d*f-a*c*e| := Int.one_le_abs hne
  have hp0 : 0≤p := by nlinarith
  rw [abs_mul, abs_of_nonneg hp0] at Habs
  have h2 := mul_le_mul_of_nonneg_right h1 hp0
  linarith

#print axioms signed_triangle_balance
end Erdos287

namespace Erdos287
/-- In the high-prime, small-cofactor range, a pair of distinct primes
cannot label two opposite directed adjacencies. -/
theorem no_reverse_shifted_pair (a b c d p q B : ℕ)
    (h₁ : b*q=a*p+1) (h₂ : c*p=d*q+1)
    (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hb : 0<b) (hbB : b≤B) (hdB : d≤B) (hbig : 2*B<p) : False := by
  have H : (b+d)*q=(a+c)*p := by
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have hdvd : p ∣ (b+d)*q := by
    rw [H]
    exact dvd_mul_left p (a+c)
  rcases hp.dvd_mul.mp hdvd with h|h
  · have hle := Nat.le_of_dvd (by omega : 0<b+d) h
    omega
  · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

#print axioms no_reverse_shifted_pair
end Erdos287
