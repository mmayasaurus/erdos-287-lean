module

public import FrontierArithmetic

@[expose] public section


namespace Erdos287

def q2 : Nat := 117856727
def h2pow : Nat := q2 ^ 127
def p2 : Nat := 2*h2pow+1
def end2 : Nat := 27*h2pow/5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem lucas_modular_checks2 :
    powModFuel 5 p2 3500 (p2-1) = 1 ∧
    powModFuel 5 p2 3500 ((p2-1)/2) ≠ 1 ∧
    powModFuel 5 p2 3500 ((p2-1)/q2) ≠ 1 := by
  decide +kernel

theorem lucas_inputs2 :
    5^(p2-1) % p2 = 1 ∧
    5^((p2-1)/2) % p2 ≠ 1 ∧
    5^((p2-1)/q2) % p2 ≠ 1 := by
  have e0 : p2 - 1 < 2^3500 := by decide +kernel
  have e1 : (p2-1)/2 < 2^3500 := by decide +kernel
  have e2 : (p2-1)/q2 < 2^3500 := by decide +kernel
  rw [← powModFuel_correct 5 p2 3500 _ e0, ← powModFuel_correct 5 p2 3500 _ e1,
    ← powModFuel_correct 5 p2 3500 _ e2]
  exact lucas_modular_checks2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2_trial_certificate :
    Nat.gcd (trialProduct q2 (List.range' 2 10855)) q2 = 1 := by
  decide +kernel

theorem q2_no_proper_divisor (d : Nat) (hd : d ∣ q2) (h2 : 2 ≤ d) (hq : d < q2) :
    False := by
  let k := q2 / d
  have eq : k*d = q2 := Nat.div_mul_cancel hd
  have hk : 2 ≤ k := by
    by_cases hh : 2 ≤ k
    · exact hh
    · exfalso
      have hk1 : k ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hh)
      have hh' : k = 0 ∨ k = 1 := (Nat.le_one_iff_eq_zero_or_eq_one).mp hk1
      rcases hh' with hz | ho
      · rw [hz, Nat.zero_mul] at eq
        exact (by decide : 0 ≠ q2) eq
      · rw [ho, Nat.one_mul] at eq
        exact (Nat.ne_of_lt hq) eq
  have hs : ¬ (10857 ≤ k ∧ 10857 ≤ d) := by
    intro ⟨h1,h2⟩
    have h := Nat.mul_le_mul h1 h2
    rw [eq] at h
    exact (by decide : ¬ 10857*10857 ≤ q2) h
  have trial : ∀ a, 2 ≤ a → a < 10857 → a ∣ q2 → False := by
    intro a hlow hhigh hdiv
    have hm : a ∈ List.range' 2 10855 := List.mem_range'.mpr ⟨a-2, by omega, by omega⟩
    have hh := Nat.dvd_gcd (dvd_trialProduct hdiv _ hm) hdiv
    rw [q2_trial_certificate] at hh
    have hh := Nat.le_of_dvd (by decide : 0 < 1) hh
    omega
  by_cases h : d < 10857
  · exact trial d h2 h hd
  · exact trial k hk (by omega) ⟨d, eq.symm⟩


theorem factor_cover2 (k : Nat) (hk : k ∣ p2-1) (hgt : 1 < k) :
    ∃ d ∈ [2,q2], d ∣ k := by
  by_cases h2 : 2 ∣ k
  · exact ⟨2, by simp, h2⟩
  by_cases hq : q2 ∣ k
  · exact ⟨q2, by simp, hq⟩
  exfalso
  have h2' : k.gcd 2 = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right k 2)
    have hne : k.gcd 2 ≠ 2 := fun h => h2 (h ▸ Nat.gcd_dvd_left k 2)
    have hpos : 0 < k.gcd 2 := Nat.gcd_pos_of_pos_right k (by decide)
    omega
  have hq' : k.gcd q2 = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < q2) (Nat.gcd_dvd_right k q2)
    have hne : k.gcd q2 ≠ q2 := fun h => hq (h ▸ Nat.gcd_dvd_left k q2)
    have hpos : 0 < k.gcd q2 := Nat.gcd_pos_of_pos_right k (by decide)
    by_cases hh : k.gcd q2 = 1
    · exact hh
    · exact (q2_no_proper_divisor _ (Nat.gcd_dvd_right k q2)
        (by omega) (by omega)).elim
  have hg := gcd_mul_one h2' (gcd_pow_one hq' 127)
  have eqN : p2-1 = 2*q2^127 := by simp [p2,h2pow]
  rw [← eqN, Nat.gcd_eq_left hk] at hg
  omega

theorem actual_full_order2 :
    ∀ r, 0 < r → r < p2-1 → 5^r % p2 ≠ 1 := by
  apply certify_full_order 5 p2 (p2-1) [2,q2] (by decide +kernel)
    (by decide +kernel) lucas_inputs2.1
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact lucas_inputs2.2.1
    · exact lucas_inputs2.2.2
  · exact factor_cover2

theorem p2_no_proper_divisor (d : Nat) (hd : d ∣ p2) (hgt : 1 < d) (hlt : d < p2) :
    False :=
  full_order_no_proper_divisor 5 p2 (by decide +kernel)
    lucas_inputs2.1 actual_full_order2 d hd hgt hlt

theorem second_window_checks :
    p2 ≤ lowerEnd + 1 ∧ lowerEnd < end2 ∧ end2 < 3*p2 ∧
    end2 < 6*h2pow ∧ 0 < (p2-1)/64 ∧ end2 ≤ 173*((p2-1)/64) := by
  decide +kernel

#print axioms p2_no_proper_divisor
#print axioms second_window_checks
end Erdos287
