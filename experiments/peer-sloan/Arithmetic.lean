import Compute
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring

namespace Windows

theorem trial_spec (p l : ℕ) (h : trial p l = true) :
    ∀ d, 2 ≤ d → d ≤ l+1 → ¬ d ∣ p := by
  induction l with
  | zero => omega
  | succ l ih =>
    simp only [trial, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    intro d hd he
    by_cases hm : d = l+2
    · subst d
      exact fun t => h.1 (Nat.mod_eq_zero_of_dvd t)
    · exact ih h.2 d hd (by omega)

theorem tiny_prime (p l : ℕ) (h : trialOK p l = true) : Nat.Prime p := by
  simp only [trialOK, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hp
  have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hp
  have hd := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  apply trial_spec p l h.2 _ hd _ (Nat.minFac_dvd p)
  by_contra hf
  have := Nat.mul_self_le_mul_self (by omega : l+2 ≤ p.minFac)
  rw [pow_two] at hm
  omega

theorem start_spec (p a i k : ℕ) (hk : k < 2^i) : start p a i k = a^k % p := by
  induction i generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, start]
  | succ i ih =>
    rw [pow_succ] at hk
    rw [start, sq, ih (k/2) (by omega)]
    have e : a^k = (a^(k/2) * a^(k/2)) * a^(k%2) := by
      rw [← pow_add, ← pow_add, show k/2+k/2+k%2=k by omega]
    rw [e]
    by_cases h : k%2=1
    · simp only [h, beq_self_eq_true, if_true, pow_one]
      rw [← Nat.mul_mod, Nat.mod_mul_mod]
    · simp only [show k%2=0 by omega, beq_iff_eq, Nat.zero_ne_one,
        if_false, pow_zero, mul_one]
      rw [← Nat.mul_mod]

theorem iter_spec (p x n : ℕ) : iter p x n % p = x^(2^n) % p := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    change (iter p x n * iter p x n % p) % p = _
    rw [Nat.mod_mod, Nat.mul_mod, ih, ← Nat.mul_mod, ← pow_add,
        pow_succ, mul_two]

theorem fast_spec (p x n : ℕ) : fast p x n % p = x^(2^n) % p := by
  have aux (k : ℕ) :
      Nat.rec (iter p x (n%32)) (fun _ y => iter p y 32) k % p =
      x^(2^(n%32+32*k)) % p := by
    induction k with
    | zero => simpa using iter_spec p x (n%32)
    | succ k ih =>
      change iter p (Nat.rec (iter p x (n%32)) (fun _ y => iter p y 32) k) 32 % p = _
      rw [iter_spec, Nat.pow_mod, ih, ← Nat.pow_mod, ← pow_mul, ← pow_add,
        Nat.mul_succ, ← Nat.add_assoc]
  unfold fast
  rw [aux, Nat.mod_add_div]

theorem twice_dvd (m k t : ℕ) (h : t ∣ k * 2^(m+1)) (hn : ¬ t ∣ k * 2^m) :
    2^(m+1) ∣ t := by
  induction m generalizing t with
  | zero =>
    rw [pow_zero, mul_one] at hn
    rw [pow_one] at h ⊢
    by_contra h2
    exact hn (((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm).dvd_of_dvd_mul_right h)
  | succ m ih =>
    rw [pow_succ _ (m+1), ← mul_assoc] at h
    have he : 2 ∣ t := by
      by_contra h2
      exact hn (((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm).dvd_of_dvd_mul_right h)
    obtain ⟨u,rfl⟩ := he
    rw [mul_comm _ 2] at h
    rw [pow_succ, mul_comm _ 2]
    apply Nat.mul_dvd_mul_left
    apply ih u ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h)
    intro he
    apply hn
    rw [pow_succ, ← mul_assoc, mul_comm _ 2]
    exact Nat.mul_dvd_mul_left _ he
end Windows
