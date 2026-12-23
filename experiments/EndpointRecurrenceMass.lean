module
public import CloseEndpointRecurrence
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace Erdos287
/-- If M has two distinct prime-power factors with product M, their
recurrences give an unavoidable reciprocal mass in the earlier prefix. -/
theorem endpoint_two_factor_mass (M p q e f : Nat) (xs : List Nat)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (he : 0 < e) (hf : 0 < f)
    (hprod : M = p^e * q^f) (hprev : ∀ d ∈ xs, 0 < d ∧ d < M)
    (hs : unitSum (xs++[M]) = 1) :
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧
      (1:ℚ)/(M - p^e : Nat) + 1/(M - q^f : Nat) ≤ 1/(a:ℚ)+1/(b:ℚ) := by
  have hM : 0 < M := by rw [hprod]; exact Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)
  have hdp : p^e ∣ M := ⟨_, hprod⟩
  have hdq : q^f ∣ M := ⟨_, by rw [hprod,Nat.mul_comm]⟩
  obtain ⟨a,ha,ha_dvd,ha_le⟩ := terminal_prime_power_recurs xs M p e hp he hM hprev hs hdp
  obtain ⟨b,hb,hb_dvd,hb_le⟩ := terminal_prime_power_recurs xs M q f hq hf hM hprev hs hdq
  refine ⟨a,ha,b,hb,?_,?_⟩
  · intro hab
    subst b
    have hcop : (p^e).Coprime (q^f) := (Nat.coprime_primes hp hq).mpr hne |>.pow _ _
    have hdiv := hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
    rw [← hprod] at hdiv
    exact (Nat.not_le_of_gt (hprev a ha).2) (Nat.le_of_dvd (hprev a ha).1 hdiv)
  · have h1 : (1:ℚ)/(M - p^e : Nat) ≤ 1/(a:ℚ) := one_div_le_one_div_of_le (by exact_mod_cast (hprev a ha).1) (by exact_mod_cast (show a ≤ M-p^e by omega))
    have h2 : (1:ℚ)/(M - q^f : Nat) ≤ 1/(b:ℚ) := one_div_le_one_div_of_le (by exact_mod_cast (hprev b hb).1) (by exact_mod_cast (show b ≤ M-q^f by omega))
    exact add_le_add h1 h2
#print axioms endpoint_two_factor_mass
end Erdos287
