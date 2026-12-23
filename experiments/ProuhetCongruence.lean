module
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Erdos287

/-- Order-two signed reciprocal numerator: exactly 2*s²*(2*n+3*s).
Thus it is divisible by every divisor of s². -/
theorem two_cell_numerator (n s : ℕ) :
    (n+s)*(n+2*s)*(n+3*s)+n*(n+s)*(n+2*s) =
    n*(n+2*s)*(n+3*s)+n*(n+s)*(n+3*s)+2*s^2*(2*n+3*s) := by ring

theorem two_cell_neutral (n s m : ℕ) (hm : m∣s^2) :
    (n+s)*(n+2*s)*(n+3*s)+n*(n+s)*(n+2*s) ≡
    n*(n+2*s)*(n+3*s)+n*(n+s)*(n+3*s) [MOD m] := by
  rw [two_cell_numerator]
  have hd : m ∣ 2*s^2*(2*n+3*s) := by
    obtain ⟨k,hk⟩ := hm
    rw [hk]
    exact ⟨2*k*(2*n+3*s), by ring⟩
  have h0 : 2*s^2*(2*n+3*s) ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr hd
  simpa using (Nat.ModEq.refl (n*(n+2*s)*(n+3*s)+n*(n+s)*(n+3*s))).add h0

/-- A product of factors congruent to an invertible anchor modulo m
is coprime to m. This lets the cleared numerator congruence pass to
the associated rational difference. -/
theorem congruent_coprime (a b m : ℕ) (h : a ≡ b [MOD m]) (hc : Nat.Coprime m a) :
    Nat.Coprime m b := by
  unfold Nat.Coprime at hc ⊢
  rw [Nat.gcd_comm] at hc ⊢
  exact h.gcd_eq.symm.trans hc

/-- The full product denominator is coprime to m when the stride is
a multiple of m and the anchor is coprime to m. -/
theorem two_cell_coprime_denominator (n s m : ℕ)
    (hm : m∣s) (hn : Nat.Coprime m n) :
    Nat.Coprime m (n*(n+s)*(n+2*s)*(n+3*s)) := by
  have h (k:ℕ) : n ≡ n+k*s [MOD m] := by
    have hd : m∣k*s := dvd_mul_of_dvd_right hm k
    have hz : k*s ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr hd
    simpa using ((Nat.ModEq.refl n).add hz).symm
  have h1 : Nat.Coprime m (n+s) := by simpa using congruent_coprime n (n+1*s) m (h 1) hn
  have h2 := congruent_coprime n (n+2*s) m (h 2) hn
  have h3 := congruent_coprime n (n+3*s) m (h 3) hn
  exact ((hn.mul_right h1).mul_right h2).mul_right h3

#print axioms two_cell_coprime_denominator
#print axioms two_cell_numerator
#print axioms two_cell_neutral
#print axioms congruent_coprime
end Erdos287
