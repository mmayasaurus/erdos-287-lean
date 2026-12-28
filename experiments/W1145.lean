module
public import W1144
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1145P : Nat := 844248221
def w1145H : Nat := w1145P^388
def w1145N : Nat := 2*w1145H
def w1145Q : Nat := w1145N-1
def w1145U : Nat := 13590*(w1145Q/5000)
private theorem w1145BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1145BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1145BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1145BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1145BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1145BasePrime853 : Nat.Prime 853 := by norm_num
private theorem w1145BasePrime844248221 : Nat.Prime 844248221 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(17,1),(41,1),(71,1),(853,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1145BasePrime2 | exact w1145BasePrime5 | exact w1145BasePrime17 | exact w1145BasePrime41 | exact w1145BasePrime71 | exact w1145BasePrime853
  · decide +kernel
theorem w1145PrimeP : w1145P.Prime := w1145BasePrime844248221
theorem w1145PrimeQ : w1145Q.Prime :=
  companion_pair_pocklington w1145P 388 w1145Q w1145N 5 11508 w1145PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1145Window : intervalExcluded (w1145Q+1) w1145U :=
  prime_power_adjacent_window_both w1145Q 0 w1145P 387 w1145Q w1145U 2 5
    w1145PrimeQ w1145PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1145Complete : intervalExcluded 2 w1145U :=
  intervalExcluded_join _ _ _ _ w1144Complete w1145Window (by decide +kernel)
theorem gap_at_least_three_w1145 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1145U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1145Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1145PrimeQ
#print axioms w1145Window
#print axioms gap_at_least_three_w1145
end Erdos287
