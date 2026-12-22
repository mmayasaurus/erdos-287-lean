module

public import PowerCertificates

@[expose] public section

namespace Erdos287

theorem two_adic_factor_cover (q j k : Nat) (hq : 1 < q)
    (primeQ : ∀ d, d ∣ q → 1 < d → d < q → False)
    (hk : k ∣ q*2^j) (hgt : 1 < k) : ∃ d ∈ [2,q], d ∣ k := by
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
  have hg := gcd_mul_one hq' (gcd_pow_one h2' j)
  rw [Nat.gcd_eq_left hk] at hg
  omega

theorem no_proper_divisor_of_two_adic_order (q j p a f : Nat)
    (hq : 1 < q) (hp : 1 < p) (he : p-1 = q*2^j)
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
    exact two_adic_factor_cover q j k hq primeQ (he ▸ hk) hgt

#print axioms no_proper_divisor_of_two_adic_order
end Erdos287
