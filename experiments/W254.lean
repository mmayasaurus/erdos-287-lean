module
public import W253
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w254P : Nat := 1482059
def w254H : Nat := w254P^534
def w254N : Nat := 2*w254H
def w254Q : Nat := w254N-1
def w254U : Nat := 13590*(w254Q/5000)
private theorem w254BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w254BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w254BasePrime3323 : Nat.Prime 3323 := by norm_num
private theorem w254BasePrime1482059 : Nat.Prime 1482059 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(223,1),(3323,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w254BasePrime2 | exact w254BasePrime223 | exact w254BasePrime3323
  · decide +kernel
theorem w254PrimeP : w254P.Prime := w254BasePrime1482059
theorem w254PrimeQ : w254Q.Prime :=
  companion_pair_pocklington w254P 534 w254Q w254N 17 10949 w254PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w254Window : intervalExcluded (w254Q+1) w254U :=
  prime_power_adjacent_window_both w254Q 0 w254P 533 w254Q w254U 2 5
    w254PrimeQ w254PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w254Complete : intervalExcluded 2 w254U :=
  intervalExcluded_join _ _ _ _ w253Complete w254Window (by decide +kernel)
theorem gap_at_least_three_w254 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w254U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w254Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w254PrimeQ
#print axioms w254Window
#print axioms gap_at_least_three_w254
end Erdos287
