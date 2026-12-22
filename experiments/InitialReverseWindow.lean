module
public import CompactReverseBox
public import HarmonicWide
public import BridgeCore
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem initial_middle_certificate : ∀ ks ∈ choices [1,2,3,4,5,6,7,8,9],
    131 ∣ (ks.map (fun k : Nat => 2520/k)).sum → 6 ∈ ks → 8 ∉ ks := by decide +kernel
private theorem initPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem initPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem initPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons initPrime3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem initPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2, 5, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons initPrime5 ((PrimeFactors.cons initPrime13 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem initPrime512783027090133713063961030028555508039934138802039507 : IsPrimeNat 512783027090133713063961030028555508039934138802039507 :=
  primeNatOfCompact 512783027090133713063961030028555508039934138802039507 2 179 [2, 3, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons initPrime3 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 (PrimeFactors.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem initPrime683710702786844950751948040038074010719912185069386009 : IsPrimeNat 683710702786844950751948040038074010719912185069386009 :=
  primeNatOfCompact 683710702786844950751948040038074010719912185069386009 3 179 [2, 2, 2, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 ((PrimeFactors.cons initPrime131 (PrimeFactors.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem initial_reverse_family (e : Nat) (q r : Nat)
    (hq : IsPrimeNat q) (hr : IsPrimeNat r)
    (hqeq : q = 6*131^(e+1)+1) (hreq : r = 8*131^(e+1)+1)
    (xs : List Nat) (hg : smallGaps xs)
    (hlo : ∀ d ∈ xs, 0 < d)
    (hhi : ∀ d ∈ xs, d ≤ 10*131^(e+1)-1)
    (hl : ∃ d ∈ xs, d ≤ 6*131^(e+1))
    (hu : ∃ d ∈ xs, 8*131^(e+1)+1 ≤ d)
    (he : numer xs = denom xs) : False := by
  let H := 131^(e+1)
  have hpH : 0 < H := Nat.pow_pos (by decide)
  have hH : 1 < H := by
    dsimp [H]
    rw [Nat.pow_succ]
    have := Nat.pow_pos (a := 131) (n := e) (by decide)
    omega
  have heqQ : q = 6*H+1 := hqeq
  have heqR : r = 8*H+1 := hreq
  have hlo' : ∀ d ∈ xs, 0 < d := hlo
  have hhi' : ∀ d ∈ xs, d ≤ 10*H-1 := hhi
  have hl' : ∃ d ∈ xs, d ≤ 6*H := hl
  have hu' : ∃ d ∈ xs, 8*H+1 ≤ d := hu
  have hp : ∀ d ∈ xs, 0 < d := hlo'
  have hx := absent_of_bounded_multiples q 0 1 1 xs hq.1 hq.2
    (smallGaps_nodup xs hg) hp he
    (by intro d hd; have := hhi' d hd; simp only [Nat.zero_add, Nat.pow_one]; omega)
    (by decide +kernel) (by simp [List.range']; exact hq.1)
  have hy := absent_of_bounded_multiples r 0 1 1 xs hr.1 hr.2
    (smallGaps_nodup xs hg) hp he
    (by intro d hd; have := hhi' d hd; simp only [Nat.zero_add, Nat.pow_one]; omega)
    (by decide +kernel) (by simp [List.range']; exact hr.1)
  have cover (d : Nat) (hd : d ∈ xs) (dvd : H ∣ d) : d/H ∈ List.range' 1 9 := by
    have h1 := hlo' d hd
    have h2 := hhi' d hd
    have h3 := Nat.div_mul_cancel dvd
    have low : 1 ≤ d/H := by
      apply Nat.le_of_not_gt
      intro h
      have hl : d/H ≤ 0 := by omega
      have hmul := Nat.mul_le_mul_left H hl
      rw [Nat.mul_comm H (d/H), h3] at hmul
      omega
    have high : d/H < 10 := (Nat.div_lt_iff_lt_mul hpH).2 (by omega)
    exact List.mem_range'.mpr ⟨d/H-1,by omega,by omega⟩
  have pp131 : ∀ d : Nat, d ∣ 131 → 1 < d → d < 131 → False := by
    intro d hd h1 h2
    have cert : ∀ d : Fin 131, 1 < d.val → ¬ d.val ∣ 131 := by decide +kernel
    exact cert ⟨d,h2⟩ h1 hd
  have hm := confined_power_row_choices 131 e 2520 1 9 xs (by decide) pp131 hg hp he cover (by decide +kernel)
  have hs : 6*H+1 ∉ xs := by
    intro hd
    apply hx _ hd
    simp [heqQ]
  have ht : 6*H ∈ xs := by
    by_cases h : 6*H ∈ xs
    · exact h
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl'
      obtain ⟨u,hum,huu⟩ := hu'
      exact no_internal_two_omissions xs (6*H) hg ⟨l,hlm,by have : l ≠ 6*H := fun e => h (e ▸ hlm); omega⟩
        ⟨u,hum,by omega⟩ h hs
  have h6 : 8*H ∉ xs := by
    intro h
    apply initial_middle_certificate _ hm.1 hm.2
    · exact (confined_row_mem_iff xs H 6 hpH).2 (by simpa [Nat.mul_comm] using ht)
    · exact (confined_row_mem_iff xs H 8 hpH).2 (by simpa [Nat.mul_comm] using h)
  have hv : 8*H+1 ∉ xs := by
    intro hd
    apply hy _ hd
    simp [heqR]
  obtain ⟨l,hlm,hll⟩ := hl'
  obtain ⟨u,hum,huu⟩ := hu'
  exact no_internal_two_omissions xs (8*H) hg ⟨l,hlm,by omega⟩
    ⟨u,hum,by have : u ≠ 8*H+1 := fun e => hv (e ▸ hum); omega⟩ h6 hv

/-- A genuine maximum-denominator window, rather than an endpoint rectangle. -/
theorem initial_reverse_window (e q r : Nat) (hq : IsPrimeNat q) (hr : IsPrimeNat r)
    (hqeq : q = 6*131^(e+1)+1) (hreq : r = 8*131^(e+1)+1)
    (hB : 0 < (6*131^(e+1))/500)
    (hU : 10*131^(e+1)-1 ≤ 1358*((6*131^(e+1))/500)) :
    intervalExcluded (8*131^(e+1)+1) (10*131^(e+1)-1) := by
  intro xs M hx hm hmax hlo hhi
  rcases hx with ⟨_, hpos', hg, he⟩
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => by have := hpos' d hd; omega
  have hmax' : ∀ d ∈ xs, d ≤ 10*131^(e+1)-1 := fun d hd => Nat.le_trans (hmax d hd) hhi
  exact initial_reverse_family e q r hq hr hqeq hreq xs hg hp hmax'
    (harmonic_low_member_wide _ _ xs (smallGaps_nodup xs hg) hB hU hmax' hp he) ⟨M,hm,hlo⟩ he
theorem initial_reverse_window25 : intervalExcluded 683710702786844950751948040038074010719912185069386009 854638378483556188439935050047592513399890231336732509 :=
  initial_reverse_window 24 512783027090133713063961030028555508039934138802039507 683710702786844950751948040038074010719912185069386009 initPrime512783027090133713063961030028555508039934138802039507 initPrime683710702786844950751948040038074010719912185069386009
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms initial_reverse_window
#print axioms initial_reverse_window25
end Erdos287
