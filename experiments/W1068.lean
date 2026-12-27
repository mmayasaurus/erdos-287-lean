module
public import W1067
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1068P : Nat := 18103687743593
def w1068H : Nat := w1068P^260
def w1068N : Nat := 8*w1068H
def w1068Q : Nat := w1068N-1
def w1068U : Nat := 13590*(w1068Q/5000)
private theorem w1068BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1068BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1068BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1068BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w1068BasePrime14563 : Nat.Prime 14563 := by norm_num
private theorem w1068BasePrime23311 : Nat.Prime 23311 := by norm_num
private theorem w1068BasePrime205723724359 : Nat.Prime 205723724359 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(101,1),(14563,1),(23311,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1068BasePrime2 | exact w1068BasePrime3 | exact w1068BasePrime101 | exact w1068BasePrime14563 | exact w1068BasePrime23311
  · decide +kernel
private theorem w1068BasePrime18103687743593 : Nat.Prime 18103687743593 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(11,1),(205723724359,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1068BasePrime2 | exact w1068BasePrime11 | exact w1068BasePrime205723724359
  · decide +kernel
theorem w1068PrimeP : w1068P.Prime := w1068BasePrime18103687743593
theorem w1068PrimeQ : w1068Q.Prime :=
  companion_pair_pocklington w1068P 260 w1068Q w1068N 3 11455 w1068PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1068Window : intervalExcluded (w1068Q+1) w1068U :=
  prime_power_adjacent_window_both w1068Q 0 w1068P 259 w1068Q w1068U 2 21
    w1068PrimeQ w1068PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1068Complete : intervalExcluded 2 w1068U :=
  intervalExcluded_join _ _ _ _ w1067Complete w1068Window (by decide +kernel)
theorem gap_at_least_three_w1068 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1068U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1068Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1068PrimeQ
#print axioms w1068Window
#print axioms gap_at_least_three_w1068
end Erdos287
