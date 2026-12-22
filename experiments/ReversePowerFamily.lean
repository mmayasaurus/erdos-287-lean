module
public import ReversePowerBox
@[expose] public section
namespace Erdos287
/-- A conditional family of three-row certificates. The two neighboring
large prime factors must satisfy the displayed linear identities.
No assertion is made that such primes exist for every exponent. -/
theorem reverse_power_family (e q r : Nat) (hq : IsPrimeNat q) (hr : IsPrimeNat r)
    (hqeq : 18*q = 7*23^(e+1)+1) (hreq : 3*r = 8*23^(e+1)-1)
    (hqb : 167483568676259 < q) (hrb : 13 < r)
    (xs : List Nat) (hg : smallGaps xs)
    (hlo : ∀ d ∈ xs, 4*23^(e+1)+1 ≤ d)
    (hhi : ∀ d ∈ xs, d ≤ 13*23^(e+1)-1)
    (hl : ∃ d ∈ xs, d ≤ 7*23^(e+1))
    (hu : ∃ d ∈ xs, 8*23^(e+1) ≤ d)
    (he : numer xs = denom xs) : False := by
  let H := 23^(e+1)
  have hpH : 0 < H := Nat.pow_pos (by decide)
  have heqQ : 18*q = 7*H+1 := hqeq
  have heqR : 3*r = 8*H-1 := hreq
  have hH : 2 < H := by omega
  have hlo' : ∀ d ∈ xs, 4*H+1 ≤ d := hlo
  have hhi' : ∀ d ∈ xs, d ≤ 13*H-1 := hhi
  have hl' : ∃ d ∈ xs, d ≤ 7*H := hl
  have hu' : ∃ d ∈ xs, 8*H ≤ d := hu
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => by have := hlo' d hd; omega
  have cover (p a K : Nat) (hpa : p*(a-1) < (4*H+1)) (hpk : (13*H-1) < p*(a+K)) (hp' : 0 < p)
      (d : Nat) (hd : d ∈ xs) (dvd : p ∣ d) : d/p ∈ List.range' a K := by
    have h1 := hlo' d hd
    have h2 := hhi' d hd
    have h3 := Nat.div_mul_cancel dvd
    have low : a ≤ d/p := by
      apply Nat.le_of_not_gt
      intro h
      have hl : d/p ≤ a-1 := by omega
      have hmul := Nat.mul_le_mul_left p hl
      rw [Nat.mul_comm p (d/p), h3] at hmul
      omega
    have high : d/p < a+K := (Nat.div_lt_iff_lt_mul hp').2 (by simpa [Nat.mul_comm] using (Nat.lt_of_le_of_lt h2 hpk))
    exact List.mem_range'.mpr ⟨d/p-a,by omega,by omega⟩

  have hx := confined_power_row_absent q 0 144403552893600 11 23 xs
    hq.1 hq.2 hg hp he
    (by simpa using cover q 11 23 (by omega) (by omega) (by omega)) (by decide +kernel) (by exact hqb)
  have hy := confined_power_row_absent r 0 12 2 3 xs
    hr.1 hr.2 hg hp he
    (by simpa using cover r 2 3 (by omega) (by omega) (by omega)) (by decide +kernel) (by exact hrb)
  have pp23 : ∀ d : Nat, d ∣ 23 → 1 < d → d < 23 → False := by
    intro d hd h1 h2
    have cert : ∀ d : Fin 23, 1 < d.val → ¬ d.val ∣ 23 := by decide +kernel
    exact cert ⟨d,h2⟩ h1 hd
  have hm := confined_power_row_choices 23 e 27720 5 8 xs (by decide) pp23 hg hp he
    (cover H 5 8 (by omega) (by omega) hpH) (by decide +kernel)
  have hs : 7*H+1 ∉ xs := by
    intro hd
    apply hx _ hd
    rw [Nat.pow_one, ← heqQ]
    exact Nat.dvd_mul_left q 18
  have ht : 7*H ∈ xs := by
    by_cases h : 7*H ∈ xs
    · exact h
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl'
      obtain ⟨u,hum,huu⟩ := hu'
      exact no_internal_two_omissions xs (7*H) hg ⟨l,hlm,by have : l ≠ 7*H := fun e => h (e ▸ hlm); omega⟩
        ⟨u,hum,by omega⟩ h hs
  have h8 : 8*H ∉ xs := by
    intro h
    apply reverse_middle_certificate _ hm.1 hm.2
    · exact (confined_row_mem_iff xs H 7 hpH).2 (by simpa [Nat.mul_comm] using ht)
    · exact (confined_row_mem_iff xs H 8 hpH).2 (by simpa [Nat.mul_comm] using h)
  have hv : 8*H-1 ∉ xs := by
    intro hd
    apply hy _ hd
    rw [Nat.pow_one, ← heqR]
    exact Nat.dvd_mul_left r 3
  obtain ⟨l,hlm,hll⟩ := hl'
  obtain ⟨u,hum,huu⟩ := hu'
  have heq : 8*H-1+1 = 8*H := by omega
  apply no_internal_two_omissions xs (8*H-1) hg ⟨l,hlm,by omega⟩
    ⟨u,hum,by have : u ≠ 8*H := fun e => h8 (e ▸ hum); omega⟩ hv
  simpa only [heq] using h8
#print axioms reverse_power_family
end Erdos287
