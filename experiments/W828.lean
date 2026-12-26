module
public import W827
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w828P : Nat := 1958411333
def w828H : Nat := w828P^366
def w828N : Nat := 6*w828H
def w828Q : Nat := w828N-1
def w828U : Nat := 13590*(w828Q/5000)
private theorem w828BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w828BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w828BasePrime599 : Nat.Prime 599 := by norm_num
private theorem w828BasePrime22091 : Nat.Prime 22091 := by norm_num
private theorem w828BasePrime1958411333 : Nat.Prime 1958411333 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(37,1),(599,1),(22091,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w828BasePrime2 | exact w828BasePrime37 | exact w828BasePrime599 | exact w828BasePrime22091
  · decide +kernel
theorem w828PrimeP : w828P.Prime := w828BasePrime1958411333
theorem w828PrimeQ : w828Q.Prime :=
  companion_pair_pocklington w828P 366 w828Q w828N 3 11301 w828PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w828Window : intervalExcluded (w828Q+1) w828U :=
  prime_power_adjacent_window_both w828Q 0 w828P 365 w828Q w828U 2 16
    w828PrimeQ w828PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w828Complete : intervalExcluded 2 w828U :=
  intervalExcluded_join _ _ _ _ w827Complete w828Window (by decide +kernel)
theorem gap_at_least_three_w828 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w828U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w828Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w828PrimeQ
#print axioms w828Window
#print axioms gap_at_least_three_w828
end Erdos287
