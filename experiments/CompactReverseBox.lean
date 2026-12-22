module
public import ReversePowerBox
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem compactBoxPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem compactBoxPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons compactBoxPrime3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem compactBoxPrime657603364741978053582013432209995733353333 : IsPrimeNat 657603364741978053582013432209995733353333 :=
  primeNatOfCompact 657603364741978053582013432209995733353333 2 139 [2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 (PrimeFactors.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem compactBoxPrime986405047112967080373020148314993600029999 : IsPrimeNat 986405047112967080373020148314993600029999 :=
  primeNatOfCompact 986405047112967080373020148314993600029999 3 140 [2, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons compactBoxPrime3 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 ((PrimeFactors.cons compactBoxPrime13 (PrimeFactors.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem compact_middle_certificate : ∀ ks ∈ choices [2,3,4,5,6],
    13 ∣ (ks.map (fun k : Nat => 60/k)).sum → 4 ∈ ks → 6 ∉ ks := by decide +kernel
/-- The obstruction uses two primes adjacent to multiples of a fixed prime power.
It is uniform in the exponent, provided both primality hypotheses hold. -/
theorem compact_reverse_family (e : Nat) (q r : Nat)
    (hq : IsPrimeNat q) (hr : IsPrimeNat r)
    (hqeq : q = 4*13^(e+1)+1) (hreq : r = 6*13^(e+1)+1)
    (xs : List Nat) (hg : smallGaps xs)
    (hlo : ∀ d ∈ xs, 13^(e+1)+1 ≤ d)
    (hhi : ∀ d ∈ xs, d ≤ 7*13^(e+1)-1)
    (hl : ∃ d ∈ xs, d ≤ 4*13^(e+1))
    (hu : ∃ d ∈ xs, 6*13^(e+1)+1 ≤ d)
    (he : numer xs = denom xs) : False := by
  let H := 13^(e+1)
  have hpH : 0 < H := Nat.pow_pos (by decide)
  have hH : 1 < H := by
    dsimp [H]
    rw [Nat.pow_succ]
    have := Nat.pow_pos (a := 13) (n := e) (by decide)
    omega
  have heqQ : q = 4*H+1 := hqeq
  have heqR : r = 6*H+1 := hreq
  have hlo' : ∀ d ∈ xs, H+1 ≤ d := hlo
  have hhi' : ∀ d ∈ xs, d ≤ 7*H-1 := hhi
  have hl' : ∃ d ∈ xs, d ≤ 4*H := hl
  have hu' : ∃ d ∈ xs, 6*H+1 ≤ d := hu
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => by have := hlo' d hd; omega
  have hx := absent_of_bounded_multiples q 0 1 1 xs hq.1 hq.2
    (smallGaps_nodup xs hg) hp he
    (by intro d hd; have := hhi' d hd; simp only [Nat.zero_add, Nat.pow_one]; omega)
    (by decide +kernel) (by simp [List.range']; exact hq.1)
  have hy := absent_of_bounded_multiples r 0 1 1 xs hr.1 hr.2
    (smallGaps_nodup xs hg) hp he
    (by intro d hd; have := hhi' d hd; simp only [Nat.zero_add, Nat.pow_one]; omega)
    (by decide +kernel) (by simp [List.range']; exact hr.1)
  have cover (d : Nat) (hd : d ∈ xs) (dvd : H ∣ d) : d/H ∈ List.range' 2 5 := by
    have h1 := hlo' d hd
    have h2 := hhi' d hd
    have h3 := Nat.div_mul_cancel dvd
    have low : 2 ≤ d/H := by
      apply Nat.le_of_not_gt
      intro h
      have hl : d/H ≤ 1 := by omega
      have hmul := Nat.mul_le_mul_left H hl
      rw [Nat.mul_comm H (d/H), h3] at hmul
      omega
    have high : d/H < 7 := (Nat.div_lt_iff_lt_mul hpH).2 (by omega)
    exact List.mem_range'.mpr ⟨d/H-2,by omega,by omega⟩
  have pp13 : ∀ d : Nat, d ∣ 13 → 1 < d → d < 13 → False := by
    intro d hd h1 h2
    have cert : ∀ d : Fin 13, 1 < d.val → ¬ d.val ∣ 13 := by decide +kernel
    exact cert ⟨d,h2⟩ h1 hd
  have hm := confined_power_row_choices 13 e 60 2 5 xs (by decide) pp13 hg hp he cover (by decide +kernel)
  have hs : 4*H+1 ∉ xs := by
    intro hd
    apply hx _ hd
    simp [heqQ]
  have ht : 4*H ∈ xs := by
    by_cases h : 4*H ∈ xs
    · exact h
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl'
      obtain ⟨u,hum,huu⟩ := hu'
      exact no_internal_two_omissions xs (4*H) hg ⟨l,hlm,by have : l ≠ 4*H := fun e => h (e ▸ hlm); omega⟩
        ⟨u,hum,by omega⟩ h hs
  have h6 : 6*H ∉ xs := by
    intro h
    apply compact_middle_certificate _ hm.1 hm.2
    · exact (confined_row_mem_iff xs H 4 hpH).2 (by simpa [Nat.mul_comm] using ht)
    · exact (confined_row_mem_iff xs H 6 hpH).2 (by simpa [Nat.mul_comm] using h)
  have hv : 6*H+1 ∉ xs := by
    intro hd
    apply hy _ hd
    simp [heqR]
  obtain ⟨l,hlm,hll⟩ := hl'
  obtain ⟨u,hum,huu⟩ := hu'
  exact no_internal_two_omissions xs (6*H) hg ⟨l,hlm,by omega⟩
    ⟨u,hum,by have : u ≠ 6*H+1 := fun e => hv (e ▸ hum); omega⟩ h6 hv
theorem compact_reverse_box37 (xs : List Nat) (hg : smallGaps xs)
    (hlo : ∀ d ∈ xs, 164400841185494513395503358052498933338334 ≤ d)
    (hhi : ∀ d ∈ xs, d ≤ 1150805888298461593768523506367492533368330)
    (hl : ∃ d ∈ xs, d ≤ 657603364741978053582013432209995733353332)
    (hu : ∃ d ∈ xs, 986405047112967080373020148314993600029999 ≤ d)
    (he : numer xs = denom xs) : False :=
  compact_reverse_family 36 657603364741978053582013432209995733353333 986405047112967080373020148314993600029999 compactBoxPrime657603364741978053582013432209995733353333 compactBoxPrime986405047112967080373020148314993600029999
    (by decide +kernel) (by decide +kernel) xs hg hlo hhi hl hu he
#print axioms compact_reverse_family
#print axioms compact_reverse_box37
end Erdos287
