module
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.Basic
@[expose] public section
namespace Erdos287

/-- For the two adjacent multiples with coprime small-sieve denominator b,
a small prime divides q exactly when it divides a*p+1 or a*p-1.
The signed adjacency orientation is encoded by equality of naturals. -/
theorem neighbor_plus_sieve (a b p q r : ℕ)
    (h : b*q=a*p+1) (hc : Nat.Coprime r b) :
    r ∣ q ↔ r ∣ a*p+1 := by
  rw [← h]
  exact hc.dvd_mul_left.symm

theorem neighbor_minus_sieve (a b p q r : ℕ)
    (h : a*p=b*q+1) (hc : Nat.Coprime r b) :
    r ∣ q ↔ r ∣ a*p-1 := by
  have he : a*p-1=b*q := by omega
  rw [he]
  exact hc.dvd_mul_left.symm

#print axioms neighbor_plus_sieve
#print axioms neighbor_minus_sieve
end Erdos287
