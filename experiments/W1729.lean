module
public import W1728
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1729P : Nat := 3303363337
def w1729H : Nat := w1729P^375
def w1729N : Nat := 6*w1729H
def w1729Q : Nat := w1729N-1
def w1729U : Nat := 13590*(w1729Q/5000)
private theorem w1729BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1729BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1729BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1729BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1729BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w1729BasePrime7919 : Nat.Prime 7919 := by norm_num
private theorem w1729BasePrime3303363337 : Nat.Prime 3303363337 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,3),(3,1),(7,1),(13,1),(191,1),(7919,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1729BasePrime2 | exact w1729BasePrime3 | exact w1729BasePrime7 | exact w1729BasePrime13 | exact w1729BasePrime191 | exact w1729BasePrime7919
  · decide +kernel
theorem w1729PrimeP : w1729P.Prime := w1729BasePrime3303363337
theorem w1729PrimeQ : w1729Q.Prime :=
  companion_pair_pocklington w1729P 375 w1729Q w1729N 3 11862 w1729PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1729Window : intervalExcluded (w1729Q+1) w1729U :=
  prime_power_adjacent_window_both w1729Q 0 w1729P 374 w1729Q w1729U 2 16
    w1729PrimeQ w1729PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1729Complete : intervalExcluded 2 w1729U :=
  intervalExcluded_join _ _ _ _ w1728Complete w1729Window (by decide +kernel)
theorem gap_at_least_three_w1729 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1729U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1729Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1729PrimeQ
#print axioms w1729Window
#print axioms gap_at_least_three_w1729
end Erdos287
