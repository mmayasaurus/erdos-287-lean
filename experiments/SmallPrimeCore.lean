module
public import Mathlib.Tactic
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- If every surviving vertex is divisible by 2 or 3, and a
multiple of 6 survives, all pairs join through that vertex. -/
theorem small_prime_core_survives (S D : Finset ℕ)
    (hpositive : ∀ n ∈ S, 0 < n)
    (hc : ∀ n ∈ S, 2 ∣ n ∨ 3 ∣ n)
    (hbridge : D.card < (S.filter (fun n => 6 ∣ n)).card) :
    ∃ z ∈ S \ D, 6 ∣ z ∧
      ∀ n ∈ S \ D, 1 < Nat.gcd n z := by
  classical
  have hne : ¬ S.filter (fun n => 6 ∣ n) ⊆ D := by
    intro h
    have := Finset.card_le_card h
    omega
  obtain ⟨z,hz,hzd⟩ := Finset.not_subset.mp hne
  have hz' := Finset.mem_filter.mp hz
  refine ⟨z,Finset.mem_sdiff.mpr ⟨hz'.1,hzd⟩,hz'.2,?_⟩
  intro n hn
  have hn' := hc n (Finset.mem_sdiff.mp hn).1
  have h2 : 2 ∣ z := dvd_trans (by decide : 2 ∣ 6) hz'.2
  have h3 : 3 ∣ z := dvd_trans (by decide : 3 ∣ 6) hz'.2
  have hpos : Nat.gcd n z ≠ 0 := by
    intro h
    have hh := Nat.gcd_dvd_left n z
    rw [h, Nat.zero_dvd] at hh
    have := hpositive n (Finset.mem_sdiff.mp hn).1
    omega
  rcases hn' with h | h
  · exact lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) (Nat.dvd_gcd h h2))
  · exact lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) (Nat.dvd_gcd h h3))

/-- Retaining residues 0,2,3,4 mod 6 never omits consecutive sites. -/
theorem mod_six_core_gap (n : ℕ) :
    (2 ∣ n ∨ 3 ∣ n) ∨ (2 ∣ (n+1) ∨ 3 ∣ (n+1)) := by
  omega

#print axioms small_prime_core_survives
#print axioms mod_six_core_gap
end Erdos287
