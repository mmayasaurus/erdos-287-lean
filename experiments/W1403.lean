module
public import W1402
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1403P : Nat := 44354447
def w1403H : Nat := w1403P^459
def w1403N : Nat := 4*w1403H
def w1403Q : Nat := w1403N-1
def w1403U : Nat := 13590*(w1403Q/5000)
private theorem w1403BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1403BasePrime5801 : Nat.Prime 5801 := by norm_num
private theorem w1403BasePrime3823 : Nat.Prime 3823 := by norm_num
private theorem w1403BasePrime44354447 : Nat.Prime 44354447 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(5801,1),(3823,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1403BasePrime2 | exact w1403BasePrime5801 | exact w1403BasePrime3823
  · decide +kernel
theorem w1403PrimeP : w1403P.Prime := w1403BasePrime44354447
theorem w1403PrimeQ : w1403Q.Prime :=
  companion_pair_pocklington w1403P 459 w1403Q w1403N 4 11663 w1403PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1403Window : intervalExcluded (w1403Q+1) w1403U :=
  prime_power_adjacent_window_both w1403Q 0 w1403P 458 w1403Q w1403U 2 10
    w1403PrimeQ w1403PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1403Complete : intervalExcluded 2 w1403U :=
  intervalExcluded_join _ _ _ _ w1402Complete w1403Window (by decide +kernel)
theorem gap_at_least_three_w1403 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1403U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1403Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1403PrimeQ
#print axioms w1403Window
#print axioms gap_at_least_three_w1403
end Erdos287
