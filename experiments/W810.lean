module
public import W809
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w810P : Nat := 1840240228753
def w810H : Nat := w810P^277
def w810N : Nat := 6*w810H
def w810Q : Nat := w810N-1
def w810U : Nat := 13590*(w810Q/5000)
private theorem w810BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w810BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w810BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w810BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w810BasePrime31139 : Nat.Prime 31139 := by norm_num
private theorem w810BasePrime29582051 : Nat.Prime 29582051 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,2),(19,1),(31139,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w810BasePrime2 | exact w810BasePrime5 | exact w810BasePrime19 | exact w810BasePrime31139
  · decide +kernel
private theorem w810BasePrime12779446033 : Nat.Prime 12779446033 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,3),(29582051,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w810BasePrime2 | exact w810BasePrime3 | exact w810BasePrime29582051
  · decide +kernel
private theorem w810BasePrime1840240228753 : Nat.Prime 1840240228753 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,2),(12779446033,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w810BasePrime2 | exact w810BasePrime3 | exact w810BasePrime12779446033
  · decide +kernel
theorem w810PrimeP : w810P.Prime := w810BasePrime1840240228753
theorem w810PrimeQ : w810Q.Prime :=
  companion_pair_pocklington w810P 277 w810Q w810N 3 11290 w810PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w810Window : intervalExcluded (w810Q+1) w810U :=
  prime_power_adjacent_window_both w810Q 0 w810P 276 w810Q w810U 2 16
    w810PrimeQ w810PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w810Complete : intervalExcluded 2 w810U :=
  intervalExcluded_join _ _ _ _ w809Complete w810Window (by decide +kernel)
theorem gap_at_least_three_w810 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w810U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w810Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w810PrimeQ
#print axioms w810Window
#print axioms gap_at_least_three_w810
end Erdos287
