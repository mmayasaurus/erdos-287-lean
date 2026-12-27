module
public import W945
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w946P : Nat := 84582203
def w946H : Nat := w946P^432
def w946N : Nat := 2*w946H
def w946Q : Nat := w946N-1
def w946U : Nat := 13590*(w946Q/5000)
private theorem w946BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w946BasePrime2383 : Nat.Prime 2383 := by norm_num
private theorem w946BasePrime17747 : Nat.Prime 17747 := by norm_num
private theorem w946BasePrime84582203 : Nat.Prime 84582203 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(2383,1),(17747,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w946BasePrime2 | exact w946BasePrime2383 | exact w946BasePrime17747
  · decide +kernel
theorem w946PrimeP : w946P.Prime := w946BasePrime84582203
theorem w946PrimeQ : w946Q.Prime :=
  companion_pair_pocklington w946P 432 w946Q w946N 9 11379 w946PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w946Window : intervalExcluded (w946Q+1) w946U :=
  prime_power_adjacent_window_both w946Q 0 w946P 431 w946Q w946U 2 5
    w946PrimeQ w946PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w946Complete : intervalExcluded 2 w946U :=
  intervalExcluded_join _ _ _ _ w945Complete w946Window (by decide +kernel)
theorem gap_at_least_three_w946 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w946U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w946Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w946PrimeQ
#print axioms w946Window
#print axioms gap_at_least_three_w946
end Erdos287
