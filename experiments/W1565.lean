module
public import W1564
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1565P : Nat := 12703089397319
def w1565H : Nat := w1565P^270
def w1565N : Nat := 2*w1565H
def w1565Q : Nat := w1565N-1
def w1565U : Nat := 13590*(w1565Q/5000)
private theorem w1565BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1565BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1565BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1565BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1565BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1565BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w1565BasePrime98081 : Nat.Prime 98081 := by norm_num
private theorem w1565BasePrime276154117333 : Nat.Prime 276154117333 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(19,1),(53,1),(233,1),(98081,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1565BasePrime2 | exact w1565BasePrime3 | exact w1565BasePrime19 | exact w1565BasePrime53 | exact w1565BasePrime233 | exact w1565BasePrime98081
  · decide +kernel
private theorem w1565BasePrime12703089397319 : Nat.Prime 12703089397319 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=19) (factorization:=[(2,1),(23,1),(276154117333,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1565BasePrime2 | exact w1565BasePrime23 | exact w1565BasePrime276154117333
  · decide +kernel
theorem w1565PrimeP : w1565P.Prime := w1565BasePrime12703089397319
theorem w1565PrimeQ : w1565Q.Prime :=
  companion_pair_pocklington w1565P 270 w1565Q w1565N 15 11756 w1565PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1565Window : intervalExcluded (w1565Q+1) w1565U :=
  prime_power_adjacent_window_both w1565Q 0 w1565P 269 w1565Q w1565U 2 5
    w1565PrimeQ w1565PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1565Complete : intervalExcluded 2 w1565U :=
  intervalExcluded_join _ _ _ _ w1564Complete w1565Window (by decide +kernel)
theorem gap_at_least_three_w1565 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1565U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1565Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1565PrimeQ
#print axioms w1565Window
#print axioms gap_at_least_three_w1565
end Erdos287
