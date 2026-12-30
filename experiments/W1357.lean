module
public import W1356
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1357P : Nat := 43770283
def w1357H : Nat := w1357P^458
def w1357N : Nat := 2*w1357H
def w1357Q : Nat := w1357N-1
def w1357U : Nat := 13590*(w1357Q/5000)
private theorem w1357BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1357BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1357BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1357BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w1357BasePrime1033 : Nat.Prime 1033 := by norm_num
private theorem w1357BasePrime7295047 : Nat.Prime 7295047 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(11,1),(107,1),(1033,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1357BasePrime2 | exact w1357BasePrime3 | exact w1357BasePrime11 | exact w1357BasePrime107 | exact w1357BasePrime1033
  · decide +kernel
private theorem w1357BasePrime43770283 : Nat.Prime 43770283 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7295047,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1357BasePrime2 | exact w1357BasePrime3 | exact w1357BasePrime7295047
  · decide +kernel
theorem w1357PrimeP : w1357P.Prime := w1357BasePrime43770283
theorem w1357PrimeQ : w1357Q.Prime :=
  companion_pair_pocklington w1357P 458 w1357Q w1357N 3 11628 w1357PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1357Window : intervalExcluded (w1357Q+1) w1357U :=
  prime_power_adjacent_window_both w1357Q 0 w1357P 457 w1357Q w1357U 2 5
    w1357PrimeQ w1357PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1357Complete : intervalExcluded 2 w1357U :=
  intervalExcluded_join _ _ _ _ w1356Complete w1357Window (by decide +kernel)
theorem gap_at_least_three_w1357 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1357U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1357Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1357PrimeQ
#print axioms w1357Window
#print axioms gap_at_least_three_w1357
end Erdos287
