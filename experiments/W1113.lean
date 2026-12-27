module
public import W1112
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1113P : Nat := 58863597173363
def w1113H : Nat := w1113P^251
def w1113N : Nat := 4*w1113H
def w1113Q : Nat := w1113N-1
def w1113U : Nat := 13590*(w1113Q/5000)
private theorem w1113BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1113BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1113BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1113BasePrime14699 : Nat.Prime 14699 := by norm_num
private theorem w1113BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1113BasePrime136769 : Nat.Prime 136769 := by norm_num
private theorem w1113BasePrime1641229 : Nat.Prime 1641229 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(136769,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1113BasePrime2 | exact w1113BasePrime3 | exact w1113BasePrime136769
  · decide +kernel
private theorem w1113BasePrime482488501421 : Nat.Prime 482488501421 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,1),(14699,1),(1641229,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1113BasePrime2 | exact w1113BasePrime5 | exact w1113BasePrime14699 | exact w1113BasePrime1641229
  · decide +kernel
private theorem w1113BasePrime58863597173363 : Nat.Prime 58863597173363 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(61,1),(482488501421,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1113BasePrime2 | exact w1113BasePrime61 | exact w1113BasePrime482488501421
  · decide +kernel
theorem w1113PrimeP : w1113P.Prime := w1113BasePrime58863597173363
theorem w1113PrimeQ : w1113Q.Prime :=
  companion_pair_pocklington w1113P 251 w1113Q w1113N 3 11485 w1113PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1113Window : intervalExcluded (w1113Q+1) w1113U :=
  prime_power_adjacent_window_both w1113Q 0 w1113P 250 w1113Q w1113U 2 10
    w1113PrimeQ w1113PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1113Complete : intervalExcluded 2 w1113U :=
  intervalExcluded_join _ _ _ _ w1112Complete w1113Window (by decide +kernel)
theorem gap_at_least_three_w1113 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1113U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1113Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1113PrimeQ
#print axioms w1113Window
#print axioms gap_at_least_three_w1113
end Erdos287
