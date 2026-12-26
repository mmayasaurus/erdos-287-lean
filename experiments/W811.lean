module
public import W810
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w811P : Nat := 5428578163
def w811H : Nat := w811P^349
def w811N : Nat := 6*w811H
def w811Q : Nat := w811N-1
def w811U : Nat := 13590*(w811Q/5000)
private theorem w811BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w811BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w811BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w811BasePrime1091 : Nat.Prime 1091 := by norm_num
private theorem w811BasePrime118471 : Nat.Prime 118471 := by norm_num
private theorem w811BasePrime5428578163 : Nat.Prime 5428578163 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(7,1),(1091,1),(118471,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w811BasePrime2 | exact w811BasePrime3 | exact w811BasePrime7 | exact w811BasePrime1091 | exact w811BasePrime118471
  · decide +kernel
theorem w811PrimeP : w811P.Prime := w811BasePrime5428578163
theorem w811PrimeQ : w811Q.Prime :=
  companion_pair_pocklington w811P 349 w811Q w811N 3 11290 w811PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w811Window : intervalExcluded (w811Q+1) w811U :=
  prime_power_adjacent_window_both w811Q 0 w811P 348 w811Q w811U 2 16
    w811PrimeQ w811PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w811Complete : intervalExcluded 2 w811U :=
  intervalExcluded_join _ _ _ _ w810Complete w811Window (by decide +kernel)
theorem gap_at_least_three_w811 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w811U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w811Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w811PrimeQ
#print axioms w811Window
#print axioms gap_at_least_three_w811
end Erdos287
