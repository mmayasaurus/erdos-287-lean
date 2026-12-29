module
public import W1285
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1286P : Nat := 3292403
def w1286H : Nat := w1286P^535
def w1286N : Nat := 6*w1286H
def w1286Q : Nat := w1286N-1
def w1286U : Nat := 13590*(w1286Q/5000)
private theorem w1286BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1286BasePrime499 : Nat.Prime 499 := by norm_num
private theorem w1286BasePrime3299 : Nat.Prime 3299 := by norm_num
private theorem w1286BasePrime3292403 : Nat.Prime 3292403 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(499,1),(3299,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1286BasePrime2 | exact w1286BasePrime499 | exact w1286BasePrime3299
  · decide +kernel
theorem w1286PrimeP : w1286P.Prime := w1286BasePrime3292403
theorem w1286PrimeQ : w1286Q.Prime :=
  companion_pair_pocklington w1286P 535 w1286Q w1286N 4 11587 w1286PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1286Window : intervalExcluded (w1286Q+1) w1286U :=
  prime_power_adjacent_window_both w1286Q 0 w1286P 534 w1286Q w1286U 2 16
    w1286PrimeQ w1286PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1286Complete : intervalExcluded 2 w1286U :=
  intervalExcluded_join _ _ _ _ w1285Complete w1286Window (by decide +kernel)
theorem gap_at_least_three_w1286 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1286U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1286Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1286PrimeQ
#print axioms w1286Window
#print axioms gap_at_least_three_w1286
end Erdos287
