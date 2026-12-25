module
public import W419
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w420P : Nat := 1542159425801
def w420H : Nat := w420P^273
def w420N : Nat := 4*w420H
def w420Q : Nat := w420N-1
def w420U : Nat := 13590*(w420Q/5000)
private theorem w420BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w420BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w420BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w420BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w420BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w420BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w420BasePrime1429 : Nat.Prime 1429 := by norm_num
private theorem w420BasePrime2526473 : Nat.Prime 2526473 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(13,1),(17,1),(1429,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w420BasePrime2 | exact w420BasePrime13 | exact w420BasePrime17 | exact w420BasePrime1429
  · decide +kernel
private theorem w420BasePrime5052947 : Nat.Prime 5052947 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(2526473,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w420BasePrime2 | exact w420BasePrime2526473
  · decide +kernel
private theorem w420BasePrime1101542447 : Nat.Prime 1101542447 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(109,1),(5052947,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w420BasePrime2 | exact w420BasePrime109 | exact w420BasePrime5052947
  · decide +kernel
private theorem w420BasePrime1542159425801 : Nat.Prime 1542159425801 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,3),(5,2),(7,1),(1101542447,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w420BasePrime2 | exact w420BasePrime5 | exact w420BasePrime7 | exact w420BasePrime1101542447
  · decide +kernel
theorem w420PrimeP : w420P.Prime := w420BasePrime1542159425801
theorem w420PrimeQ : w420Q.Prime :=
  companion_pair_pocklington w420P 273 w420Q w420N 3 11057 w420PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w420Window : intervalExcluded (w420Q+1) w420U :=
  prime_power_adjacent_window_both w420Q 0 w420P 272 w420Q w420U 2 10
    w420PrimeQ w420PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w420Complete : intervalExcluded 2 w420U :=
  intervalExcluded_join _ _ _ _ w419Complete w420Window (by decide +kernel)
theorem gap_at_least_three_w420 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w420U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w420Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w420PrimeQ
#print axioms w420Window
#print axioms gap_at_least_three_w420
end Erdos287
