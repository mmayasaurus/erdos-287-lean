module
public import W942
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w943P : Nat := 5334937
def w943H : Nat := w943P^509
def w943N : Nat := 2*w943H
def w943Q : Nat := w943N-1
def w943U : Nat := 13590*(w943Q/5000)
private theorem w943BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w943BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w943BasePrime222289 : Nat.Prime 222289 := by norm_num
private theorem w943BasePrime5334937 : Nat.Prime 5334937 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(222289,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w943BasePrime2 | exact w943BasePrime3 | exact w943BasePrime222289
  · decide +kernel
theorem w943PrimeP : w943P.Prime := w943BasePrime5334937
theorem w943PrimeQ : w943Q.Prime :=
  companion_pair_pocklington w943P 509 w943Q w943N 3 11377 w943PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w943Window : intervalExcluded (w943Q+1) w943U :=
  prime_power_adjacent_window_both w943Q 0 w943P 508 w943Q w943U 2 5
    w943PrimeQ w943PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w943Complete : intervalExcluded 2 w943U :=
  intervalExcluded_join _ _ _ _ w942Complete w943Window (by decide +kernel)
theorem gap_at_least_three_w943 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w943U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w943Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w943PrimeQ
#print axioms w943Window
#print axioms gap_at_least_three_w943
end Erdos287
