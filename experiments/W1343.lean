module
public import W1342
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1343P : Nat := 129990169
def w1343H : Nat := w1343P^431
def w1343N : Nat := 2*w1343H
def w1343Q : Nat := w1343N-1
def w1343U : Nat := 13590*(w1343Q/5000)
private theorem w1343BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1343BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1343BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1343BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1343BasePrime23447 : Nat.Prime 23447 := by norm_num
private theorem w1343BasePrime129990169 : Nat.Prime 129990169 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=43) (factorization:=[(2,3),(3,2),(7,1),(11,1),(23447,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1343BasePrime2 | exact w1343BasePrime3 | exact w1343BasePrime7 | exact w1343BasePrime11 | exact w1343BasePrime23447
  · decide +kernel
theorem w1343PrimeP : w1343P.Prime := w1343BasePrime129990169
theorem w1343PrimeQ : w1343Q.Prime :=
  companion_pair_pocklington w1343P 431 w1343Q w1343N 3 11620 w1343PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1343Window : intervalExcluded (w1343Q+1) w1343U :=
  prime_power_adjacent_window_both w1343Q 0 w1343P 430 w1343Q w1343U 2 5
    w1343PrimeQ w1343PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1343Complete : intervalExcluded 2 w1343U :=
  intervalExcluded_join _ _ _ _ w1342Complete w1343Window (by decide +kernel)
theorem gap_at_least_three_w1343 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1343U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1343Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1343PrimeQ
#print axioms w1343Window
#print axioms gap_at_least_three_w1343
end Erdos287
