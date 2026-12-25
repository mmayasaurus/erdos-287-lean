module
public import W422
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w423P : Nat := 397784809
def w423H : Nat := w423P^387
def w423N : Nat := 2*w423H
def w423Q : Nat := w423N-1
def w423U : Nat := 13590*(w423Q/5000)
private theorem w423BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w423BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w423BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w423BasePrime5749 : Nat.Prime 5749 := by norm_num
private theorem w423BasePrime397784809 : Nat.Prime 397784809 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,3),(3,2),(31,2),(5749,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w423BasePrime2 | exact w423BasePrime3 | exact w423BasePrime31 | exact w423BasePrime5749
  · decide +kernel
theorem w423PrimeP : w423P.Prime := w423BasePrime397784809
theorem w423PrimeQ : w423Q.Prime :=
  companion_pair_pocklington w423P 387 w423Q w423N 3 11058 w423PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w423Window : intervalExcluded (w423Q+1) w423U :=
  prime_power_adjacent_window_both w423Q 0 w423P 386 w423Q w423U 2 5
    w423PrimeQ w423PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w423Complete : intervalExcluded 2 w423U :=
  intervalExcluded_join _ _ _ _ w422Complete w423Window (by decide +kernel)
theorem gap_at_least_three_w423 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w423U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w423Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w423PrimeQ
#print axioms w423Window
#print axioms gap_at_least_three_w423
end Erdos287
