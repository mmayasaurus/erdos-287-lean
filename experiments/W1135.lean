module
public import W1134
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1135P : Nat := 2392039157
def w1135H : Nat := w1135P^369
def w1135N : Nat := 6*w1135H
def w1135Q : Nat := w1135N-1
def w1135U : Nat := 13590*(w1135Q/5000)
private theorem w1135BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1135BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1135BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w1135BasePrime419 : Nat.Prime 419 := by norm_num
private theorem w1135BasePrime1087 : Nat.Prime 1087 := by norm_num
private theorem w1135BasePrime2392039157 : Nat.Prime 2392039157 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(101,1),(419,1),(1087,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1135BasePrime2 | exact w1135BasePrime13 | exact w1135BasePrime101 | exact w1135BasePrime419 | exact w1135BasePrime1087
  · decide +kernel
theorem w1135PrimeP : w1135P.Prime := w1135BasePrime2392039157
theorem w1135PrimeQ : w1135Q.Prime :=
  companion_pair_pocklington w1135P 369 w1135Q w1135N 4 11500 w1135PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1135Window : intervalExcluded (w1135Q+1) w1135U :=
  prime_power_adjacent_window_both w1135Q 0 w1135P 368 w1135Q w1135U 2 16
    w1135PrimeQ w1135PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1135Complete : intervalExcluded 2 w1135U :=
  intervalExcluded_join _ _ _ _ w1134Complete w1135Window (by decide +kernel)
theorem gap_at_least_three_w1135 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1135U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1135Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1135PrimeQ
#print axioms w1135Window
#print axioms gap_at_least_three_w1135
end Erdos287
