module

public import MersenneWindow
public import RestrictedCofactors

@[expose] public section

namespace Erdos287

/-- Extend the Mersenne window above twice the power of two by first
eliminating the larger multiple of that power. -/
theorem mersenne_wide_interval (k p U : Nat) (hk : 7 ≤ k) (hpk : p+1 = 2^k)
    (primeP : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hu : U ≤ 173*(p/64)) (hthree : U < 3*p) :
    intervalExcluded p U := by
  intro xs M hx hm hmax hlo hhi
  obtain ⟨_,hpos',hg,he⟩ := hx
  let P := 2^k
  have hpP : p+1 = P := hpk
  have hP : 0 < P := Nat.pow_pos (by decide)
  have hP128 : 128 ≤ P := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hp : 3 < p := by omega
  have hmax' : ∀ d ∈ xs, d ≤ U := fun d hd => Nat.le_trans (hmax d hd) hhi
  have ht : ∀ d ∈ xs, d < 4*P := fun d hd => by have := hmax' d hd; omega
  have hpos : ∀ d ∈ xs, 0 < d := fun d hd => Nat.zero_lt_of_lt (hpos' d hd)
  have hn := smallGaps_nodup _ hg
  have omitP := absent_of_bounded_multiples p 0 2 2 xs (by omega) primeP hn hpos he
    (by intro d hd; have := hmax' d hd; simp only [Nat.zero_add,Nat.pow_one]; omega)
    (by decide) (by change 3 < p; exact hp)
  have op : p ∉ xs := fun h => omitP p h (by simp)
  have omitUpper := absent_of_bounded_multiples 2 k 1 1 xs (by decide)
    (by intro r _ lo hi; omega) hn hpos he
    (by intro d hd; rw [Nat.pow_succ]; have := ht d hd; omega)
    (by decide) (by decide)
  have h2P : P*2 ∉ xs := fun h => omitUpper _ h (by rw [Nat.pow_succ]; exact Nat.dvd_refl (P*2))
  let t := k-1
  have htk : t+1=k := by dsimp [t]; omega
  have hc : ∀ d ∈ xs, P ∣ d → d/P ∈ [1] := by
    intro d hd hv
    have hq : 0 < d/P := Nat.div_pos (Nat.le_of_dvd (hpos d hd) hv) hP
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
  have oP : P ∉ xs := fun h => omittedLower P h (by rw [htk]; exact Nat.dvd_refl P)
  have hb : 0 < p/64 := by omega
  obtain ⟨d,hd,hdlo⟩ := harmonic_low_member p U xs hn hb hu hmax' hpos he
  have hleft : d < p := Nat.lt_of_le_of_ne hdlo (fun e => op (e ▸ hd))
  have hright : p+1 < M := by
    have he0 : M ≠ p := fun e => op (e ▸ hm)
    have he1 : M ≠ P := fun e => oP (e ▸ hm)
    omega
  exact no_internal_two_omissions xs p hg ⟨d,hd,hleft⟩ ⟨M,hm,hright⟩ op
    (by simpa [hpP] using oP)

/-- A small instance checks the extended regime above 2^14-1. -/
theorem excluded_wide_window8191 : intervalExcluded 8191 21971 := by
  refine mersenne_wide_interval 13 8191 21971 (by decide) (by decide) ?_ (by decide) (by decide)
  intro r hr hlo hhi
  exact no_proper_divisor_by_trial 8191 91 (by decide) (by decide) (by decide +kernel)
    r hr (by omega) hhi

#print axioms mersenne_wide_interval
end Erdos287
