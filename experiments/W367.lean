module
public import W366
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w367P : Nat := 5033807
def w367H : Nat := w367P^495
def w367N : Nat := 4*w367H
def w367Q : Nat := w367N-1
def w367U : Nat := 13590*(w367Q/5000)
private theorem w367BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w367BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w367BasePrime19213 : Nat.Prime 19213 := by norm_num
private theorem w367BasePrime5033807 : Nat.Prime 5033807 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(131,1),(19213,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w367BasePrime2 | exact w367BasePrime131 | exact w367BasePrime19213
  · decide +kernel
theorem w367PrimeP : w367P.Prime := w367BasePrime5033807
theorem w367PrimeQ : w367Q.Prime :=
  companion_pair_pocklington w367P 495 w367Q w367N 4 11024 w367PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w367Window : intervalExcluded (w367Q+1) w367U :=
  prime_power_adjacent_window_both w367Q 0 w367P 494 w367Q w367U 2 10
    w367PrimeQ w367PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w367Complete : intervalExcluded 2 w367U :=
  intervalExcluded_join _ _ _ _ w366Complete w367Window (by decide +kernel)
theorem gap_at_least_three_w367 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w367U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w367Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w367PrimeQ
#print axioms w367Window
#print axioms gap_at_least_three_w367
end Erdos287
