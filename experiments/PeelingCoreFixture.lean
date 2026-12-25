import Mathlib.Tactic
open scoped BigOperators
namespace PeelingCoreFixture
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def coreStarts : Finset ℕ := {264,284,308,320,328,332,356,364,376,412,424,428,436,444,468,472,476,484,496,516,544,552,580,584,636,648,656,664,688,704,712,720,736,748,776,780,800,804,824,868,872,884,900,912,944,948,980}
def relevant : Finset ℕ := {47,53,59,67,71,73,79,83,89,97,103,107,109}
def primes : Finset ℕ := relevant
def row (p : ℕ) : Finset ℕ := coreStarts.filter fun n=>p∣n ∨ p∣n+1

theorem core_count : coreStarts.card=47 := by decide +kernel
theorem core_spacing : ∀ n∈coreStarts, 263<n ∧ n+1<1000 ∧ n%4=0 := by decide +kernel
theorem every_core_touched : ∀ n∈coreStarts, ∃ p∈primes,n∈row p := by decide +kernel
theorem core_min_degree : ∀ p∈primes,(row p).card=0 ∨ 3≤(row p).card := by decide +kernel

theorem relevant_primes_verified : ∀ p∈primes, Nat.Prime p ∧ 2000<p^2 := by decide +kernel
theorem obstruction : ¬∃ p∈primes,(row p).Nonempty ∧ (row p).card≤2 := by
  rintro ⟨p,hp,hn,hc⟩
  have := core_min_degree p hp
  have := Finset.card_pos.mpr hn
  omega

/-- Every actual pair endpoint's large prime divisor is listed in the core.
Individual bounded checks are split by start to avoid huge kernel recursion. -/
theorem relevant_coverage : ∀ n∈coreStarts, ∀ p∈Finset.Icc 45 1000,
    (p∣n ∨ p∣n+1) → Nat.Prime p → p∈primes := by
  intro n hn
  simp only [coreStarts,Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem full_prime_core_min_degree (p : ℕ) (hp : p∈Finset.Icc 45 1000) (hprime : Nat.Prime p) :
    (row p).card=0 ∨ 3≤(row p).card := by
  by_cases he : (row p).Nonempty
  · obtain ⟨n,hn⟩ := he
    have hh := Finset.mem_filter.mp hn
    exact core_min_degree p (relevant_coverage n hh.1 p hp hh.2 hprime)
  · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he))

#print axioms full_prime_core_min_degree
#print axioms relevant_coverage
#print axioms obstruction
#print axioms every_core_touched
#print axioms core_min_degree
end PeelingCoreFixture
