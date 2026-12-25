module
public import W423
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w424P : Nat := 2096746703
def w424H : Nat := w424P^357
def w424N : Nat := 6*w424H
def w424Q : Nat := w424N-1
def w424U : Nat := 13590*(w424Q/5000)
private theorem w424BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w424BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w424BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w424BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w424BasePrime6959 : Nat.Prime 6959 := by norm_num
private theorem w424BasePrime1048373351 : Nat.Prime 1048373351 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,2),(23,1),(131,1),(6959,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w424BasePrime2 | exact w424BasePrime5 | exact w424BasePrime23 | exact w424BasePrime131 | exact w424BasePrime6959
  · decide +kernel
private theorem w424BasePrime2096746703 : Nat.Prime 2096746703 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(1048373351,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w424BasePrime2 | exact w424BasePrime1048373351
  · decide +kernel
theorem w424PrimeP : w424P.Prime := w424BasePrime2096746703
theorem w424PrimeQ : w424Q.Prime :=
  companion_pair_pocklington w424P 357 w424Q w424N 3 11059 w424PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w424Window : intervalExcluded (w424Q+1) w424U :=
  prime_power_adjacent_window_both w424Q 0 w424P 356 w424Q w424U 2 16
    w424PrimeQ w424PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w424Complete : intervalExcluded 2 w424U :=
  intervalExcluded_join _ _ _ _ w423Complete w424Window (by decide +kernel)
theorem gap_at_least_three_w424 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w424U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w424Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w424PrimeQ
#print axioms w424Window
#print axioms gap_at_least_three_w424
end Erdos287
