module
public import W1604
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1605P : Nat := 5850136249
def w1605H : Nat := w1605P^363
def w1605N : Nat := 2*w1605H
def w1605Q : Nat := w1605N-1
def w1605U : Nat := 13590*(w1605Q/5000)
private theorem w1605BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1605BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1605BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1605BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1605BasePrime471481 : Nat.Prime 471481 := by norm_num
private theorem w1605BasePrime5850136249 : Nat.Prime 5850136249 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(11,1),(47,1),(471481,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1605BasePrime2 | exact w1605BasePrime3 | exact w1605BasePrime11 | exact w1605BasePrime47 | exact w1605BasePrime471481
  · decide +kernel
theorem w1605PrimeP : w1605P.Prime := w1605BasePrime5850136249
theorem w1605PrimeQ : w1605Q.Prime :=
  companion_pair_pocklington w1605P 363 w1605Q w1605N 3 11780 w1605PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1605Window : intervalExcluded (w1605Q+1) w1605U :=
  prime_power_adjacent_window_both w1605Q 0 w1605P 362 w1605Q w1605U 2 5
    w1605PrimeQ w1605PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1605Complete : intervalExcluded 2 w1605U :=
  intervalExcluded_join _ _ _ _ w1604Complete w1605Window (by decide +kernel)
theorem gap_at_least_three_w1605 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1605U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1605Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1605PrimeQ
#print axioms w1605Window
#print axioms gap_at_least_three_w1605
end Erdos287
