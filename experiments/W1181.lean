module
public import W1180
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1181P : Nat := 13809517
def w1181H : Nat := w1181P^486
def w1181N : Nat := 2*w1181H
def w1181Q : Nat := w1181N-1
def w1181U : Nat := 13590*(w1181Q/5000)
private theorem w1181BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1181BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1181BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1181BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1181BasePrime2081 : Nat.Prime 2081 := by norm_num
private theorem w1181BasePrime13809517 : Nat.Prime 13809517 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(7,1),(79,1),(2081,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1181BasePrime2 | exact w1181BasePrime3 | exact w1181BasePrime7 | exact w1181BasePrime79 | exact w1181BasePrime2081
  · decide +kernel
theorem w1181PrimeP : w1181P.Prime := w1181BasePrime13809517
theorem w1181PrimeQ : w1181Q.Prime :=
  companion_pair_pocklington w1181P 486 w1181Q w1181N 3 11530 w1181PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1181Window : intervalExcluded (w1181Q+1) w1181U :=
  prime_power_adjacent_window_both w1181Q 0 w1181P 485 w1181Q w1181U 2 5
    w1181PrimeQ w1181PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1181Complete : intervalExcluded 2 w1181U :=
  intervalExcluded_join _ _ _ _ w1180Complete w1181Window (by decide +kernel)
theorem gap_at_least_three_w1181 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1181U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1181Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1181PrimeQ
#print axioms w1181Window
#print axioms gap_at_least_three_w1181
end Erdos287
