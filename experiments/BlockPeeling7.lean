import Mathlib.Tactic
/-! Three residual switch weights are pairwise coprime and cannot
be isolated by any singleton test under an integer rescaling. -/
theorem residual_pairwise_coprime : Nat.Coprime 88 59 ∧ Nat.Coprime 88 39 ∧ Nat.Coprime 59 39 := by decide
theorem no_isolated_scaled (a b c k q : ℕ) (hab : a.Coprime b)
    (ha : q∣k*a) (hb : q∣k*b) : q∣k*c := by
  have h : q∣Nat.gcd (k*a) (k*b) := Nat.dvd_gcd ha hb
  rw [Nat.gcd_mul_left,hab.gcd_eq_one,mul_one] at h
  exact dvd_mul_of_dvd_left h _
theorem no_singleton_core (k q : ℕ) :
    (q∣k*88 → q∣k*59 → q∣k*39) ∧
    (q∣k*88 → q∣k*39 → q∣k*59) ∧
    (q∣k*59 → q∣k*39 → q∣k*88) := by
  exact ⟨no_isolated_scaled 88 59 39 k q (by decide),
    no_isolated_scaled 88 39 59 k q (by decide),
    no_isolated_scaled 59 39 88 k q (by decide)⟩
theorem core_num_exact :
    (1214928:ℚ)/(117*118)=88 ∧
    (1214928:ℚ)/(143*144)=59 ∧
    (1214928:ℚ)/(176*177)=39 := by norm_num
theorem core_mod15_inj :
    Function.Injective (fun x : Fin 3→Bool => (∑ i,if x i then (![88,59,39] : Fin 3→ℕ) i else 0)%15) := by decide +kernel
#print axioms no_singleton_core
#print axioms core_mod15_inj
