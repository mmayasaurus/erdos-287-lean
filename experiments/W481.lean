module
public import W480
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w481P : Nat := 6458813
def w481H : Nat := w481P^490
def w481N : Nat := 6*w481H
def w481Q : Nat := w481N-1
def w481U : Nat := 13590*(w481Q/5000)
private theorem w481BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w481BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w481BasePrime39383 : Nat.Prime 39383 := by norm_num
private theorem w481BasePrime6458813 : Nat.Prime 6458813 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(41,1),(39383,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w481BasePrime2 | exact w481BasePrime41 | exact w481BasePrime39383
  · decide +kernel
theorem w481PrimeP : w481P.Prime := w481BasePrime6458813
theorem w481PrimeQ : w481Q.Prime :=
  companion_pair_pocklington w481P 490 w481Q w481N 3 11089 w481PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w481Window : intervalExcluded (w481Q+1) w481U :=
  prime_power_adjacent_window_both w481Q 0 w481P 489 w481Q w481U 2 16
    w481PrimeQ w481PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w481Complete : intervalExcluded 2 w481U :=
  intervalExcluded_join _ _ _ _ w480Complete w481Window (by decide +kernel)
theorem gap_at_least_three_w481 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w481U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w481Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w481PrimeQ
#print axioms w481Window
#print axioms gap_at_least_three_w481
end Erdos287
