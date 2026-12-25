module
public import W484
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w485P : Nat := 8615156531
def w485H : Nat := w485P^336
def w485N : Nat := 2*w485H
def w485Q : Nat := w485N-1
def w485U : Nat := 13590*(w485Q/5000)
private theorem w485BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w485BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w485BasePrime9337 : Nat.Prime 9337 := by norm_num
private theorem w485BasePrime92269 : Nat.Prime 92269 := by norm_num
private theorem w485BasePrime8615156531 : Nat.Prime 8615156531 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,1),(9337,1),(92269,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w485BasePrime2 | exact w485BasePrime5 | exact w485BasePrime9337 | exact w485BasePrime92269
  · decide +kernel
theorem w485PrimeP : w485P.Prime := w485BasePrime8615156531
theorem w485PrimeQ : w485Q.Prime :=
  companion_pair_pocklington w485P 336 w485Q w485N 17 11092 w485PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w485Window : intervalExcluded (w485Q+1) w485U :=
  prime_power_adjacent_window_both w485Q 0 w485P 335 w485Q w485U 2 5
    w485PrimeQ w485PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w485Complete : intervalExcluded 2 w485U :=
  intervalExcluded_join _ _ _ _ w484Complete w485Window (by decide +kernel)
theorem gap_at_least_three_w485 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w485U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w485Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w485PrimeQ
#print axioms w485Window
#print axioms gap_at_least_three_w485
end Erdos287
