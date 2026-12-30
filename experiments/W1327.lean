module
public import W1326
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1327P : Nat := 3958225903
def w1327H : Nat := w1327P^364
def w1327N : Nat := 8*w1327H
def w1327Q : Nat := w1327N-1
def w1327U : Nat := 13590*(w1327Q/5000)
private theorem w1327BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1327BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1327BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w1327BasePrime943783 : Nat.Prime 943783 := by norm_num
private theorem w1327BasePrime3958225903 : Nat.Prime 3958225903 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(233,1),(943783,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1327BasePrime2 | exact w1327BasePrime3 | exact w1327BasePrime233 | exact w1327BasePrime943783
  · decide +kernel
theorem w1327PrimeP : w1327P.Prime := w1327BasePrime3958225903
theorem w1327PrimeQ : w1327Q.Prime :=
  companion_pair_pocklington w1327P 364 w1327Q w1327N 3 11610 w1327PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1327Window : intervalExcluded (w1327Q+1) w1327U :=
  prime_power_adjacent_window_both w1327Q 0 w1327P 363 w1327Q w1327U 2 21
    w1327PrimeQ w1327PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1327Complete : intervalExcluded 2 w1327U :=
  intervalExcluded_join _ _ _ _ w1326Complete w1327Window (by decide +kernel)
theorem gap_at_least_three_w1327 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1327U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1327Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1327PrimeQ
#print axioms w1327Window
#print axioms gap_at_least_three_w1327
end Erdos287
