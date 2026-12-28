module
public import W1157
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1158P : Nat := 23659820017
def w1158H : Nat := w1158P^334
def w1158N : Nat := 6*w1158H
def w1158Q : Nat := w1158N-1
def w1158U : Nat := 13590*(w1158Q/5000)
private theorem w1158BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1158BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1158BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1158BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1158BasePrime269 : Nat.Prime 269 := by norm_num
private theorem w1158BasePrime26177 : Nat.Prime 26177 := by norm_num
private theorem w1158BasePrime70416131 : Nat.Prime 70416131 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(269,1),(26177,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1158BasePrime2 | exact w1158BasePrime5 | exact w1158BasePrime269 | exact w1158BasePrime26177
  · decide +kernel
private theorem w1158BasePrime23659820017 : Nat.Prime 23659820017 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,4),(3,1),(7,1),(70416131,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1158BasePrime2 | exact w1158BasePrime3 | exact w1158BasePrime7 | exact w1158BasePrime70416131
  · decide +kernel
theorem w1158PrimeP : w1158P.Prime := w1158BasePrime23659820017
theorem w1158PrimeQ : w1158Q.Prime :=
  companion_pair_pocklington w1158P 334 w1158Q w1158N 3 11514 w1158PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1158Window : intervalExcluded (w1158Q+1) w1158U :=
  prime_power_adjacent_window_both w1158Q 0 w1158P 333 w1158Q w1158U 2 16
    w1158PrimeQ w1158PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1158Complete : intervalExcluded 2 w1158U :=
  intervalExcluded_join _ _ _ _ w1157Complete w1158Window (by decide +kernel)
theorem gap_at_least_three_w1158 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1158U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1158Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1158PrimeQ
#print axioms w1158Window
#print axioms gap_at_least_three_w1158
end Erdos287
