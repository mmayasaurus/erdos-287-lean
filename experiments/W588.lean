module
public import W587
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w588P : Nat := 938047307
def w588H : Nat := w588P^374
def w588N : Nat := 6*w588H
def w588Q : Nat := w588N-1
def w588U : Nat := 13590*(w588Q/5000)
private theorem w588BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w588BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w588BasePrime839 : Nat.Prime 839 := by norm_num
private theorem w588BasePrime79861 : Nat.Prime 79861 := by norm_num
private theorem w588BasePrime938047307 : Nat.Prime 938047307 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(839,1),(79861,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w588BasePrime2 | exact w588BasePrime7 | exact w588BasePrime839 | exact w588BasePrime79861
  · decide +kernel
theorem w588PrimeP : w588P.Prime := w588BasePrime938047307
theorem w588PrimeQ : w588Q.Prime :=
  companion_pair_pocklington w588P 374 w588Q w588N 3 11151 w588PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w588Window : intervalExcluded (w588Q+1) w588U :=
  prime_power_adjacent_window_both w588Q 0 w588P 373 w588Q w588U 2 16
    w588PrimeQ w588PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w588Complete : intervalExcluded 2 w588U :=
  intervalExcluded_join _ _ _ _ w587Complete w588Window (by decide +kernel)
theorem gap_at_least_three_w588 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w588U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w588Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w588PrimeQ
#print axioms w588Window
#print axioms gap_at_least_three_w588
end Erdos287
