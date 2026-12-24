module
public import PrimeRowScaled
@[expose] public section
open scoped BigOperators
namespace Erdos287
/-- The flow balance is valid on arbitrary distinct rational coordinates,
not just the original prime labels. -/
theorem rational_row_flow_balance (P : Finset ℕ) (x : ℕ → ℚ)
    (w : ℕ → ℕ → ℚ) (a : ℕ → ℚ)
    (hs : ∀ p q, w p q = w q p) (hd : ∀ p, w p p = 0)
    (hx : Function.Injective x)
    (hr : ∀ p ∈ P, a p + ∑ q ∈ P, w p q / (x q - x p) = 0) :
    ∑ p ∈ P, ∑ q ∈ P, w p q = 2 * ∑ p ∈ P, x p * a p := by
  classical
  let f (p q : ℕ) : ℚ := x p * (w p q / (x q - x p))
  have hpair (p q : ℕ) : f p q + f q p = -w p q := by
    by_cases h : p = q
    · subst q
      simp [f, hd]
    · have hq : x q - x p ≠ 0 := sub_ne_zero.mpr (fun e => h (hx e).symm)
      have hp : x p - x q ≠ 0 := sub_ne_zero.mpr (fun e => h (hx e))
      dsimp [f]
      rw [← hs p q]
      field_simp
      <;> ring
  have hrow (p : ℕ) (hp : p ∈ P) : ∑ q ∈ P, f p q = -x p * a p := by
    simp only [f, ← Finset.mul_sum]
    have h := hr p hp
    have h' : ∑ q ∈ P, w p q / (x q - x p) = -a p := by linarith
    rw [h']
    ring
  have hswap : ∑ p ∈ P, ∑ q ∈ P, f q p = ∑ p ∈ P, ∑ q ∈ P, f p q :=
    Finset.sum_comm
  have htot : (∑ p ∈ P, ∑ q ∈ P, f p q) + (∑ p ∈ P, ∑ q ∈ P, f q p) =
      -(∑ p ∈ P, ∑ q ∈ P, w p q) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, hpair, Finset.sum_neg_distrib]
  have hsum : ∑ p ∈ P, ∑ q ∈ P, f p q = -(∑ p ∈ P, x p * a p) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hrow p hp]
    ring
  rw [hswap, hsum] at htot
  linarith
#print axioms rational_row_flow_balance

/-- Normalized lifts are small when p/s and q/t are close, even for
primes p and q far apart. -/
theorem normalized_difference_identity (p q s t : ℚ) (hs : s ≠ 0) (ht : t ≠ 0) :
    s*q - t*p = s*t*(q/t - p/s) := by field_simp <;> ring
#print axioms normalized_difference_identity
/-- Scaled modular cofactors may be reduced by different multiples of p
while preserving their original inverses after undoing the row scale. -/
theorem scaled_cofactor_modular (p : ℕ) [Fact p.Prime]
    (Q : Finset ℕ) (c : ℕ → ℕ) (t z : ℕ → ℤ) (A : ℤ) (s : ZMod p)
    (hs : s ≠ 0) (hc : ∀ q ∈ Q, (c q : ZMod p) ≠ 0)
    (ht : ∀ q ∈ Q, (t q : ZMod p) = s * (c q : ZMod p))
    (hz : ∀ q ∈ Q, z q * t q = A)
    (hr : ∑ q ∈ Q, (1 : ZMod p) / (c q : ZMod p) = 0) :
    (p : ℤ) ∣ ∑ q ∈ Q, z q := by
  have hrow : ∀ q ∈ Q, (z q : ZMod p) = ((A : ZMod p)/s) / (c q : ZMod p) := by
    intro q hq
    have he := congrArg (fun x : ℤ => (x : ZMod p)) (hz q hq)
    push_cast at he
    rw [ht q hq] at he
    apply (eq_div_iff (hc q hq)).2
    apply (eq_div_iff hs).2
    simpa [mul_assoc, mul_comm, mul_left_comm] using he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  calc
    _ = ∑ q ∈ Q, ((A : ZMod p)/s) / (c q : ZMod p) := Finset.sum_congr rfl hrow
    _ = ((A : ZMod p)/s) * ∑ q ∈ Q, (1 : ZMod p) / (c q : ZMod p) := by
      rw [Finset.mul_sum]
      simp [div_eq_mul_inv]
    _ = 0 := by rw [hr, mul_zero]

/-- Cross-band example with prime labels 101,211,307 and scales 1,2,3.
The normalized row numerator at 101 has shrunk from 158 to 13. -/
theorem normalized_triangle_fixture :
    (211 - 101 : ℕ) = 110 ∧ (307 - 101 : ℕ) = 206 ∧
    (1*211-2*101 : ℤ) = 9 ∧ (1*307-3*101 : ℤ) = 4 ∧
    (36/9+36/4 : ℕ) = 13 ∧ 13 < 101 ∧
    (11330/110+11330/206 : ℕ) = 158 := by decide +kernel

#print axioms scaled_cofactor_modular
#print axioms normalized_triangle_fixture
end Erdos287
