module
public import SplitDenominators
public import CoverLCM
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
namespace Erdos287
/-- Every divisor of the largest denominator divides a common multiple of
all earlier denominators, since the suffix consists of exactly one term. -/
theorem terminal_den_dvd_cover (xs : List Nat) (M A : Nat)
    (hM : 0 < M) (hA : 0 < A)
    (hxs : ∀ d ∈ xs, 0 < d ∧ d ∣ A)
    (hs : unitSum (xs++[M]) = 1) : M ∣ A := by
  have h : (unitSum xs).den ∣ A := reduced_den_divides_common_multiple xs A hA
    (fun d hd => (hxs d hd).1) (fun d hd => (hxs d hd).2)
  rw [split_reduced_den_equal xs [M] hs] at h
  have e : (unitSum [M]).den = M := by
    simp [unitSum, Rat.inv_def]
    rw [← Rat.normalize_eq_mkRat hM.ne', Rat.normalize_eq]; simp
  simpa [e] using h
theorem prime_power_lcm_member (xs : List Nat) (p e : Nat)
    (hp : p.Prime) (he : 0 < e) (hpos : ∀ d ∈ xs, 0 < d)
    (hd : p^e ∣ listLCM xs) : ∃ d ∈ xs, p^e ∣ d := by
  induction xs with
  | nil => simp [listLCM] at hd
           rcases hd with h | h
           · exact (hp.ne_one h).elim
           · omega
  | cons a tail ih =>
    have ha : a ≠ 0 := (hpos a (by simp)).ne'
    have ht : ∀ d ∈ tail, 0 < d := fun d hd => hpos d (by simp [hd])
    have hL : listLCM tail ≠ 0 := (listLCM_pos tail ht).ne'
    change p^e ∣ a.lcm (listLCM tail) at hd
    have hle := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hL)).mp hd
    rw [Nat.factorization_lcm ha hL] at hle
    change e ≤ max (a.factorization p) ((listLCM tail).factorization p) at hle
    by_cases h : e ≤ a.factorization p
    · exact ⟨a, by simp, (hp.pow_dvd_iff_le_factorization ha).mpr h⟩
    · have hr : e ≤ (listLCM tail).factorization p := by omega
      obtain ⟨d, hmem, hdvd⟩ := ih ht ((hp.pow_dvd_iff_le_factorization hL).mpr hr)
      exact ⟨d, by simp [hmem], hdvd⟩

/-- Every prime power dividing a terminal denominator recurs earlier. -/
theorem terminal_prime_power_recurs (xs : List Nat) (M p e : Nat)
    (hp : p.Prime) (he : 0 < e) (hM : 0 < M)
    (hprev : ∀ d ∈ xs, 0 < d ∧ d < M)
    (hs : unitSum (xs++[M]) = 1) (hd : p^e ∣ M) :
    ∃ d ∈ xs, p^e ∣ d ∧ d + p^e ≤ M := by
  have pos : ∀ d ∈ xs, 0 < d := fun d hd => (hprev d hd).1
  have hcover := terminal_den_dvd_cover xs M (listLCM xs) hM (listLCM_pos xs pos)
    (fun d hd => ⟨pos d hd, dvd_listLCM xs d hd⟩) hs
  obtain ⟨d, hm, hd'⟩ := prime_power_lcm_member xs p e hp he pos (Nat.dvd_trans hd hcover)
  refine ⟨d,hm,hd',?_⟩
  obtain ⟨a,ha⟩ := hd'
  obtain ⟨b,hb⟩ := hd
  have hl := (hprev d hm).2
  have hpow : 0 < p^e := Nat.pow_pos hp.pos
  have hab : a < b := by rw [ha,hb] at hl; exact Nat.lt_of_mul_lt_mul_left hl
  rw [ha,hb, ← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by omega)
/-- A prime-power terminal denominator is impossible, since no earlier
positive integer can share its full prime power. -/
theorem terminal_prime_power_impossible (xs : List Nat) (p e : Nat)
    (hp : p.Prime) (he : 0 < e)
    (hprev : ∀ d ∈ xs, 0 < d ∧ d < p^e)
    (hs : unitSum (xs++[p^e]) = 1) : False := by
  obtain ⟨d,hm,_,h⟩ := terminal_prime_power_recurs xs (p^e) p e hp he
    (Nat.pow_pos hp.pos) hprev hs (dvd_refl _)
  have hh := (hprev d hm).1
  omega
#print axioms terminal_prime_power_impossible
#print axioms prime_power_lcm_member
#print axioms terminal_prime_power_recurs
#print axioms terminal_den_dvd_cover
end Erdos287
