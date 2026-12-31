module
public import W1431
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1432P : Nat := 2088005761
def w1432H : Nat := w1432P^377
def w1432N : Nat := 8*w1432H
def w1432Q : Nat := w1432N-1
def w1432U : Nat := 13590*(w1432Q/5000)
private theorem w1432BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1432BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1432BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1432BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1432BasePrime19079 : Nat.Prime 19079 := by norm_num
private theorem w1432BasePrime2088005761 : Nat.Prime 2088005761 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,7),(3,2),(5,1),(19,1),(19079,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1432BasePrime2 | exact w1432BasePrime3 | exact w1432BasePrime5 | exact w1432BasePrime19 | exact w1432BasePrime19079
  · decide +kernel
theorem w1432PrimeP : w1432P.Prime := w1432BasePrime2088005761
theorem w1432PrimeQ : w1432Q.Prime :=
  companion_pair_pocklington w1432P 377 w1432Q w1432N 3 11676 w1432PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1432Window : intervalExcluded (w1432Q+1) w1432U :=
  prime_power_adjacent_window_both w1432Q 0 w1432P 376 w1432Q w1432U 2 21
    w1432PrimeQ w1432PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1432Complete : intervalExcluded 2 w1432U :=
  intervalExcluded_join _ _ _ _ w1431Complete w1432Window (by decide +kernel)
theorem gap_at_least_three_w1432 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1432U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1432Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1432PrimeQ
#print axioms w1432Window
#print axioms gap_at_least_three_w1432
end Erdos287
