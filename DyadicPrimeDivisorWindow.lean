module

public import MersenneWide

@[expose] public section

namespace Erdos287

/-- Every positive multiple of the dyadic pivot is absent through 3P−1. -/
theorem dyadic_pivot_absent (k U : Nat) (hk : 0 < k)
    (hthree : U < 3*2^k) (xs : List Nat) (hn : xs.Nodup)
    (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax' : ∀ d ∈ xs, d ≤ U) : ∀ d ∈ xs, ¬2^k ∣ d := by
  let P := 2^k
  change U < 3*P at hthree
  have hP : 0 < P := Nat.pow_pos (by decide)
  have omitUpper := absent_of_bounded_multiples 2 k 1 1 xs (by decide)
    (by intro r _ lo hi; omega) hn hpos he
    (by intro d hd; rw [Nat.pow_succ]; have := hmax' d hd; omega)
    (by decide) (by decide)
  have h2P : P*2 ∉ xs := fun h => omitUpper _ h (by rw [Nat.pow_succ]; exact Nat.dvd_refl (P*2))
  let t := k-1
  have htk : t+1=k := by dsimp [t]; omega
  have hc : ∀ d ∈ xs, P ∣ d → d/P ∈ [1] := by
    intro d hd hv
    have hq' : 0 < d/P := Nat.div_pos (Nat.le_of_dvd (hpos d hd) hv) hP
    have hb : d/P < 3 := (Nat.div_lt_iff_lt_mul hP).mpr
      (by have := hmax' d hd; omega)
    have hh : d/P ≠ 2 := fun e => by
      have h := Nat.div_mul_cancel hv
      rw [e,Nat.mul_comm] at h
      exact h2P (h.symm ▸ hd)
    simp only [List.mem_singleton]
    omega
  have omittedLower := absent_with_cofactor_cover 2 t 1 xs [1] (by decide)
    (by intro r _ lo hi; omega) hn hpos he (by rw [htk]; exact hc)
    (by decide) (by decide)
  rw [htk] at omittedLower
  exact omittedLower

/-- One certified prime divisor of either neighbor of a dyadic pivot suffices.
The divisor need not be the entire odd neighbor or its odd part. -/
theorem dyadic_adjacent_prime_divisor_window
    (k q n U A K : Nat) (hk : 0 < k)
    (hqn : (n = 2^k ∧ q ∣ n+1) ∨ (n+1 = 2^k ∧ q ∣ n))
    (hq : 1 < q) (primeQ : ∀ r, r ∣ q → 1 < r → r < q → False)
    (hthree : U < 3*2^k) (hbudget : U < (K+1)*q)
    (hA : ∀ c ∈ List.range' 1 K, c ∣ A ∧ 0 < A/c)
    (hB : ((List.range' 1 K).map (fun c => A/c)).sum < q)
    (hblock : 0 < n/64) (hU : U ≤ 173*(n/64)) :
    intervalExcluded n U := by
  intro xs M hx hm hmax hlo hhi
  obtain ⟨_,hpos',hg,he⟩ := hx
  have hmax' : ∀ d ∈ xs, d ≤ U := fun d hd => Nat.le_trans (hmax d hd) hhi
  have hpos : ∀ d ∈ xs, 0 < d := fun d hd => Nat.zero_lt_of_lt (hpos' d hd)
  have hn := smallGaps_nodup _ hg
  have hpow := dyadic_pivot_absent k U hk hthree xs hn hpos he hmax'
  have hp : 2^k ∉ xs := fun hd => hpow _ hd (Nat.dvd_refl _)
  have hprime := absent_of_bounded_multiples q 0 A K xs hq primeQ hn hpos he
    (by simpa using fun d hd => Nat.lt_of_le_of_lt (hmax' d hd) hbudget) hA hB
  have ho : n ∉ xs ∧ n+1 ∉ xs := by
    rcases hqn with ⟨he,hq⟩ | ⟨he,hq⟩
    · exact ⟨fun h => hp (he ▸ h), fun h => hprime _ h (by simpa using hq)⟩
    · exact ⟨fun h => hprime _ h (by simpa using hq), fun h => hp (he ▸ h)⟩
  obtain ⟨d,hd,hnd⟩ := harmonic_low_member n U xs hn hblock hU hmax' hpos he
  have hleft : d < n := Nat.lt_of_le_of_ne hnd (fun eq => ho.1 (eq ▸ hd))
  have hright : n+1 < M := by
    have h0 : M ≠ n := fun e => ho.1 (e ▸ hm)
    have h1 : M ≠ n+1 := fun e => ho.2 (e ▸ hm)
    omega
  exact no_internal_two_omissions xs n hg ⟨d,hd,hleft⟩ ⟨M,hm,hright⟩ ho.1 ho.2

#print axioms dyadic_pivot_absent
#print axioms dyadic_adjacent_prime_divisor_window
end Erdos287
