module
public import W1501
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1502P : Nat := 5161381
def w1502H : Nat := w1502P^525
def w1502N : Nat := 2*w1502H
def w1502Q : Nat := w1502N-1
def w1502U : Nat := 13590*(w1502Q/5000)
private theorem w1502BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1502BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1502BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1502BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1502BasePrime12289 : Nat.Prime 12289 := by norm_num
private theorem w1502BasePrime5161381 : Nat.Prime 5161381 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(3,1),(5,1),(7,1),(12289,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1502BasePrime2 | exact w1502BasePrime3 | exact w1502BasePrime5 | exact w1502BasePrime7 | exact w1502BasePrime12289
  · decide +kernel
theorem w1502PrimeP : w1502P.Prime := w1502BasePrime5161381
theorem w1502PrimeQ : w1502Q.Prime :=
  companion_pair_pocklington w1502P 525 w1502Q w1502N 21 11710 w1502PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1502Window : intervalExcluded (w1502Q+1) w1502U :=
  prime_power_adjacent_window_both w1502Q 0 w1502P 524 w1502Q w1502U 2 5
    w1502PrimeQ w1502PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1502Complete : intervalExcluded 2 w1502U :=
  intervalExcluded_join _ _ _ _ w1501Complete w1502Window (by decide +kernel)
theorem gap_at_least_three_w1502 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1502U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1502Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1502PrimeQ
#print axioms w1502Window
#print axioms gap_at_least_three_w1502
end Erdos287
