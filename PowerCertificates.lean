module

public import FrontierArithmetic

@[expose] public section


namespace Erdos287

theorem no_proper_divisor_by_trial (q B : Nat) (hB : 2 ≤ B) (hsmall : q < B*B)
    (hcert : Nat.gcd (trialProduct q (List.range' 2 (B-2))) q = 1)
    (d : Nat) (hd : d ∣ q) (h2 : 2 ≤ d) (hq : d < q) : False := by
  let k := q/d
  have e : k*d = q := Nat.div_mul_cancel hd
  have hk : 2 ≤ k := by
    by_cases hh : 2 ≤ k
    · exact hh
    · exfalso
      have h' : k ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h' with hz | ho
      · simp [hz] at e
        omega
      · simp [ho] at e
        omega
  have hbound : ¬ (B ≤ k ∧ B ≤ d) := by
    intro ⟨hk',hd'⟩
    have hh := Nat.mul_le_mul hk' hd'
    omega
  have trial : ∀ a, 2 ≤ a → a < B → a ∣ q → False := by
    intro a hal hau had
    have hm : a ∈ List.range' 2 (B-2) := List.mem_range'.mpr ⟨a-2, by omega, by omega⟩
    have hh := Nat.dvd_gcd (dvd_trialProduct had _ hm) had
    rw [hcert] at hh
    have hh := Nat.le_of_dvd (by decide : 0 < 1) hh
    omega
  by_cases h : d < B
  · exact trial d h2 h hd
  · exact trial k hk (by omega) ⟨d,e.symm⟩

theorem two_power_factor_cover (q j k : Nat) (hq : 1 < q)
    (primeQ : ∀ d, d ∣ q → 1 < d → d < q → False)
    (hk : k ∣ 2*q^j) (hgt : 1 < k) : ∃ d ∈ [2,q], d ∣ k := by
  by_cases h2 : 2 ∣ k
  · exact ⟨2, by simp, h2⟩
  by_cases hqd : q ∣ k
  · exact ⟨q, by simp, hqd⟩
  exfalso
  have h2' : k.gcd 2 = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right k 2)
    have hne : k.gcd 2 ≠ 2 := fun h => h2 (h ▸ Nat.gcd_dvd_left k 2)
    have hpos := Nat.gcd_pos_of_pos_right k (by decide : 0 < 2)
    omega
  have hq' : k.gcd q = 1 := by
    have hle := Nat.le_of_dvd (by omega : 0 < q) (Nat.gcd_dvd_right k q)
    have hne : k.gcd q ≠ q := fun h => hqd (h ▸ Nat.gcd_dvd_left k q)
    have hpos := Nat.gcd_pos_of_pos_right k (by omega : 0 < q)
    by_cases h : k.gcd q = 1
    · exact h
    · exact (primeQ _ (Nat.gcd_dvd_right k q) (by omega) (by omega)).elim
  have hg := gcd_mul_one h2' (gcd_pow_one hq' j)
  rw [Nat.gcd_eq_left hk] at hg
  omega

theorem no_proper_divisor_of_power_order (q j p a f : Nat)
    (hq : 1 < q) (hp : 1 < p) (he : p-1 = 2*q^j)
    (primeQ : ∀ d, d ∣ q → 1 < d → d < q → False)
    (hbound : p-1 < 2^f)
    (ha : powModFuel a p f (p-1) = 1)
    (h2 : powModFuel a p f ((p-1)/2) ≠ 1)
    (hqp : powModFuel a p f ((p-1)/q) ≠ 1)
    (d : Nat) (hd : d ∣ p) (hd1 : 1 < d) (hdp : d < p) : False := by
  rw [powModFuel_correct a p f _ hbound] at ha
  apply full_order_no_proper_divisor a p hp ha _ d hd hd1 hdp
  apply certify_full_order a p (p-1) [2,q] hp (by omega) ha
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [← powModFuel_correct a p f _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hbound)]
    rcases hc with rfl | rfl
    · exact h2
    · exact hqp
  · intro k hk hgt
    exact two_power_factor_cover q j k hq primeQ (he ▸ hk) hgt
end Erdos287
