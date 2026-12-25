module
public import W368
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w369P : Nat := 135984503
def w369H : Nat := w369P^408
def w369N : Nat := 2*w369H
def w369Q : Nat := w369N-1
def w369U : Nat := 13590*(w369Q/5000)
private theorem w369BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w369BasePrime1093 : Nat.Prime 1093 := by norm_num
private theorem w369BasePrime62207 : Nat.Prime 62207 := by norm_num
private theorem w369BasePrime135984503 : Nat.Prime 135984503 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(1093,1),(62207,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w369BasePrime2 | exact w369BasePrime1093 | exact w369BasePrime62207
  · decide +kernel
theorem w369PrimeP : w369P.Prime := w369BasePrime135984503
theorem w369PrimeQ : w369Q.Prime :=
  companion_pair_pocklington w369P 408 w369Q w369N 9 11026 w369PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w369Window : intervalExcluded (w369Q+1) w369U :=
  prime_power_adjacent_window_both w369Q 0 w369P 407 w369Q w369U 2 5
    w369PrimeQ w369PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w369Complete : intervalExcluded 2 w369U :=
  intervalExcluded_join _ _ _ _ w368Complete w369Window (by decide +kernel)
theorem gap_at_least_three_w369 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w369U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w369Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w369PrimeQ
#print axioms w369Window
#print axioms gap_at_least_three_w369
end Erdos287
