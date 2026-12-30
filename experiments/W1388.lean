module
public import W1387
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1388P : Nat := 4556996665667
def w1388H : Nat := w1388P^277
def w1388N : Nat := 6*w1388H
def w1388Q : Nat := w1388N-1
def w1388U : Nat := 13590*(w1388Q/5000)
private theorem w1388BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1388BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1388BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1388BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w1388BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w1388BasePrime25799 : Nat.Prime 25799 := by norm_num
private theorem w1388BasePrime4188416053 : Nat.Prime 4188416053 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(83,1),(163,1),(25799,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1388BasePrime2 | exact w1388BasePrime3 | exact w1388BasePrime83 | exact w1388BasePrime163 | exact w1388BasePrime25799
  · decide +kernel
private theorem w1388BasePrime2278498332833 : Nat.Prime 2278498332833 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(17,1),(4188416053,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1388BasePrime2 | exact w1388BasePrime17 | exact w1388BasePrime4188416053
  · decide +kernel
private theorem w1388BasePrime4556996665667 : Nat.Prime 4556996665667 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(2278498332833,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1388BasePrime2 | exact w1388BasePrime2278498332833
  · decide +kernel
theorem w1388PrimeP : w1388P.Prime := w1388BasePrime4556996665667
theorem w1388PrimeQ : w1388Q.Prime :=
  companion_pair_pocklington w1388P 277 w1388Q w1388N 4 11652 w1388PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1388Window : intervalExcluded (w1388Q+1) w1388U :=
  prime_power_adjacent_window_both w1388Q 0 w1388P 276 w1388Q w1388U 2 16
    w1388PrimeQ w1388PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1388Complete : intervalExcluded 2 w1388U :=
  intervalExcluded_join _ _ _ _ w1387Complete w1388Window (by decide +kernel)
theorem gap_at_least_three_w1388 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1388U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1388Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1388PrimeQ
#print axioms w1388Window
#print axioms gap_at_least_three_w1388
end Erdos287
