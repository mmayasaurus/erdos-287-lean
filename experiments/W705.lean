module
public import W704
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w705P : Nat := 3089892761
def w705H : Nat := w705P^356
def w705N : Nat := 8*w705H
def w705Q : Nat := w705N-1
def w705U : Nat := 13590*(w705Q/5000)
private theorem w705BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w705BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w705BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w705BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w705BasePrime22861 : Nat.Prime 22861 := by norm_num
private theorem w705BasePrime3089892761 : Nat.Prime 3089892761 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,3),(5,1),(31,1),(109,1),(22861,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w705BasePrime2 | exact w705BasePrime5 | exact w705BasePrime31 | exact w705BasePrime109 | exact w705BasePrime22861
  · decide +kernel
theorem w705PrimeP : w705P.Prime := w705BasePrime3089892761
theorem w705PrimeQ : w705Q.Prime :=
  companion_pair_pocklington w705P 356 w705Q w705N 3 11227 w705PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w705Window : intervalExcluded (w705Q+1) w705U :=
  prime_power_adjacent_window_both w705Q 0 w705P 355 w705Q w705U 2 21
    w705PrimeQ w705PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w705Complete : intervalExcluded 2 w705U :=
  intervalExcluded_join _ _ _ _ w704Complete w705Window (by decide +kernel)
theorem gap_at_least_three_w705 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w705U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w705Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w705PrimeQ
#print axioms w705Window
#print axioms gap_at_least_three_w705
end Erdos287
