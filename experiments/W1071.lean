module
public import W1070
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1071P : Nat := 3792472993
def w1071H : Nat := w1071P^360
def w1071N : Nat := 2*w1071H
def w1071Q : Nat := w1071N-1
def w1071U : Nat := 13590*(w1071Q/5000)
private theorem w1071BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1071BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1071BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1071BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1071BasePrime2221 : Nat.Prime 2221 := by norm_num
private theorem w1071BasePrime3792472993 : Nat.Prime 3792472993 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,5),(3,2),(7,2),(11,2),(2221,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1071BasePrime2 | exact w1071BasePrime3 | exact w1071BasePrime7 | exact w1071BasePrime11 | exact w1071BasePrime2221
  · decide +kernel
theorem w1071PrimeP : w1071P.Prime := w1071BasePrime3792472993
theorem w1071PrimeQ : w1071Q.Prime :=
  companion_pair_pocklington w1071P 360 w1071Q w1071N 15 11458 w1071PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1071Window : intervalExcluded (w1071Q+1) w1071U :=
  prime_power_adjacent_window_both w1071Q 0 w1071P 359 w1071Q w1071U 2 5
    w1071PrimeQ w1071PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1071Complete : intervalExcluded 2 w1071U :=
  intervalExcluded_join _ _ _ _ w1070Complete w1071Window (by decide +kernel)
theorem gap_at_least_three_w1071 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1071U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1071Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1071PrimeQ
#print axioms w1071Window
#print axioms gap_at_least_three_w1071
end Erdos287
