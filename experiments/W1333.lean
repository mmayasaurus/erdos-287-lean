module
public import W1332
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1333P : Nat := 84127229
def w1333H : Nat := w1333P^441
def w1333N : Nat := 6*w1333H
def w1333Q : Nat := w1333N-1
def w1333U : Nat := 13590*(w1333Q/5000)
private theorem w1333BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1333BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1333BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1333BasePrime35053 : Nat.Prime 35053 := by norm_num
private theorem w1333BasePrime3505301 : Nat.Prime 3505301 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,2),(35053,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1333BasePrime2 | exact w1333BasePrime5 | exact w1333BasePrime35053
  · decide +kernel
private theorem w1333BasePrime21031807 : Nat.Prime 21031807 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(3505301,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1333BasePrime2 | exact w1333BasePrime3 | exact w1333BasePrime3505301
  · decide +kernel
private theorem w1333BasePrime84127229 : Nat.Prime 84127229 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(21031807,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1333BasePrime2 | exact w1333BasePrime21031807
  · decide +kernel
theorem w1333PrimeP : w1333P.Prime := w1333BasePrime84127229
theorem w1333PrimeQ : w1333Q.Prime :=
  companion_pair_pocklington w1333P 441 w1333Q w1333N 3 11614 w1333PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1333Window : intervalExcluded (w1333Q+1) w1333U :=
  prime_power_adjacent_window_both w1333Q 0 w1333P 440 w1333Q w1333U 2 16
    w1333PrimeQ w1333PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1333Complete : intervalExcluded 2 w1333U :=
  intervalExcluded_join _ _ _ _ w1332Complete w1333Window (by decide +kernel)
theorem gap_at_least_three_w1333 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1333U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1333Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1333PrimeQ
#print axioms w1333Window
#print axioms gap_at_least_three_w1333
end Erdos287
