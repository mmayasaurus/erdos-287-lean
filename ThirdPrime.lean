module

public import SecondPrime

@[expose] public section


namespace Erdos287

def q3 : Nat := 117965279
def h3pow : Nat := q3 ^ 127
def p3 : Nat := 2*h3pow+1
def end3 : Nat := 27*h3pow/5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem lucas_modular_checks3 :
    powModFuel 7 p3 3500 (p3-1) = 1 ∧
    powModFuel 7 p3 3500 ((p3-1)/2) ≠ 1 ∧
    powModFuel 7 p3 3500 ((p3-1)/q3) ≠ 1 := by
  decide +kernel

theorem lucas_inputs3 :
    7^(p3-1) % p3 = 1 ∧
    7^((p3-1)/2) % p3 ≠ 1 ∧
    7^((p3-1)/q3) % p3 ≠ 1 := by
  have e0 : p3 - 1 < 2^3500 := by decide +kernel
  have e1 : (p3-1)/2 < 2^3500 := by decide +kernel
  have e2 : (p3-1)/q3 < 2^3500 := by decide +kernel
  rw [← powModFuel_correct 7 p3 3500 _ e0, ← powModFuel_correct 7 p3 3500 _ e1,
    ← powModFuel_correct 7 p3 3500 _ e2]
  exact lucas_modular_checks3


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3_trial_certificate :
    Nat.gcd (trialProduct q3 (List.range' 2 10860)) q3 = 1 := by
  decide +kernel

theorem q3_no_proper_divisor (d : Nat) (hd : d ∣ q3) (h3 : 2 ≤ d) (hq : d < q3) :
    False := by
  let k := q3 / d
  have eq : k*d = q3 := Nat.div_mul_cancel hd
  have hk : 2 ≤ k := by
    by_cases hh : 2 ≤ k
    · exact hh
    · exfalso
      have hk1 : k ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hh)
      have hh' : k = 0 ∨ k = 1 := (Nat.le_one_iff_eq_zero_or_eq_one).mp hk1
      rcases hh' with hz | ho
      · rw [hz, Nat.zero_mul] at eq
        exact (by decide : 0 ≠ q3) eq
      · rw [ho, Nat.one_mul] at eq
        exact (Nat.ne_of_lt hq) eq
  have hs : ¬ (10862 ≤ k ∧ 10862 ≤ d) := by
    intro ⟨h1,h3⟩
    have h := Nat.mul_le_mul h1 h3
    rw [eq] at h
    exact (by decide : ¬ 10862*10862 ≤ q3) h
  have trial : ∀ a, 2 ≤ a → a < 10862 → a ∣ q3 → False := by
    intro a hlow hhigh hdiv
    have hm : a ∈ List.range' 2 10860 := List.mem_range'.mpr ⟨a-2, by omega, by omega⟩
    have hh := Nat.dvd_gcd (dvd_trialProduct hdiv _ hm) hdiv
    rw [q3_trial_certificate] at hh
    have hh := Nat.le_of_dvd (by decide : 0 < 1) hh
    omega
  by_cases h : d < 10862
  · exact trial d h3 h hd
  · exact trial k hk (by omega) ⟨d, eq.symm⟩


theorem factor_cover3 (k : Nat) (hk : k ∣ p3-1) (hgt : 1 < k) :
    ∃ d ∈ [2,q3], d ∣ k := by
  by_cases h2 : 2 ∣ k
  · exact ⟨2, by simp, h2⟩
  by_cases hq : q3 ∣ k
  · exact ⟨q3, by simp, hq⟩
  exfalso
  have h2' : k.gcd 2 = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right k 2)
    have hne : k.gcd 2 ≠ 2 := fun h => h2 (h ▸ Nat.gcd_dvd_left k 2)
    have hpos : 0 < k.gcd 2 := Nat.gcd_pos_of_pos_right k (by decide)
    omega
  have hq' : k.gcd q3 = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < q3) (Nat.gcd_dvd_right k q3)
    have hne : k.gcd q3 ≠ q3 := fun h => hq (h ▸ Nat.gcd_dvd_left k q3)
    have hpos : 0 < k.gcd q3 := Nat.gcd_pos_of_pos_right k (by decide)
    by_cases hh : k.gcd q3 = 1
    · exact hh
    · exact (q3_no_proper_divisor _ (Nat.gcd_dvd_right k q3)
        (by omega) (by omega)).elim
  have hg := gcd_mul_one h2' (gcd_pow_one hq' 127)
  have eqN : p3-1 = 2*q3^127 := by simp [p3,h3pow]
  rw [← eqN, Nat.gcd_eq_left hk] at hg
  omega

theorem actual_full_order3 :
    ∀ r, 0 < r → r < p3-1 → 7^r % p3 ≠ 1 := by
  apply certify_full_order 7 p3 (p3-1) [2,q3] (by decide +kernel)
    (by decide +kernel) lucas_inputs3.1
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact lucas_inputs3.2.1
    · exact lucas_inputs3.2.2
  · exact factor_cover3

theorem p3_no_proper_divisor (d : Nat) (hd : d ∣ p3) (hgt : 1 < d) (hlt : d < p3) :
    False :=
  full_order_no_proper_divisor 7 p3 (by decide +kernel)
    lucas_inputs3.1 actual_full_order3 d hd hgt hlt

theorem third_window_checks :
    p3 ≤ end2 + 1 ∧ end2 < end3 ∧ end3 < 3*p3 ∧
    end3 < 6*h3pow ∧ 0 < (p3-1)/64 ∧ end3 ≤ 173*((p3-1)/64) := by
  decide +kernel

#print axioms p3_no_proper_divisor
#print axioms third_window_checks
end Erdos287
