module
public import W464
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w465P : Nat := 26604037
def w465H : Nat := w465P^449
def w465N : Nat := 6*w465H
def w465Q : Nat := w465N-1
def w465U : Nat := 13590*(w465Q/5000)
private theorem w465BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w465BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w465BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w465BasePrime19973 : Nat.Prime 19973 := by norm_num
private theorem w465BasePrime26604037 : Nat.Prime 26604037 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(37,1),(19973,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w465BasePrime2 | exact w465BasePrime3 | exact w465BasePrime37 | exact w465BasePrime19973
  · decide +kernel
theorem w465PrimeP : w465P.Prime := w465BasePrime26604037
theorem w465PrimeQ : w465Q.Prime :=
  companion_pair_pocklington w465P 449 w465Q w465N 4 11079 w465PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w465Window : intervalExcluded (w465Q+1) w465U :=
  prime_power_adjacent_window_both w465Q 0 w465P 448 w465Q w465U 2 16
    w465PrimeQ w465PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w465Complete : intervalExcluded 2 w465U :=
  intervalExcluded_join _ _ _ _ w464Complete w465Window (by decide +kernel)
theorem gap_at_least_three_w465 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w465U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w465Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w465PrimeQ
#print axioms w465Window
#print axioms gap_at_least_three_w465
end Erdos287
