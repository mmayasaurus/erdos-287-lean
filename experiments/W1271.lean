module
public import W1270
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1271P : Nat := 4469347
def w1271H : Nat := w1271P^524
def w1271N : Nat := 2*w1271H
def w1271Q : Nat := w1271N-1
def w1271U : Nat := 13590*(w1271Q/5000)
private theorem w1271BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1271BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1271BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1271BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1271BasePrime449 : Nat.Prime 449 := by norm_num
private theorem w1271BasePrime4469347 : Nat.Prime 4469347 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(7,1),(79,1),(449,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1271BasePrime2 | exact w1271BasePrime3 | exact w1271BasePrime7 | exact w1271BasePrime79 | exact w1271BasePrime449
  · decide +kernel
theorem w1271PrimeP : w1271P.Prime := w1271BasePrime4469347
theorem w1271PrimeQ : w1271Q.Prime :=
  companion_pair_pocklington w1271P 524 w1271Q w1271N 9 11579 w1271PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1271Window : intervalExcluded (w1271Q+1) w1271U :=
  prime_power_adjacent_window_both w1271Q 0 w1271P 523 w1271Q w1271U 2 5
    w1271PrimeQ w1271PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1271Complete : intervalExcluded 2 w1271U :=
  intervalExcluded_join _ _ _ _ w1270Complete w1271Window (by decide +kernel)
theorem gap_at_least_three_w1271 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1271U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1271Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1271PrimeQ
#print axioms w1271Window
#print axioms gap_at_least_three_w1271
end Erdos287
