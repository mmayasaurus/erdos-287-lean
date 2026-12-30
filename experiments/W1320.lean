module
public import W1319
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1320P : Nat := 9358421
def w1320H : Nat := w1320P^501
def w1320N : Nat := 4*w1320H
def w1320Q : Nat := w1320N-1
def w1320U : Nat := 13590*(w1320Q/5000)
private theorem w1320BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1320BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1320BasePrime293 : Nat.Prime 293 := by norm_num
private theorem w1320BasePrime1597 : Nat.Prime 1597 := by norm_num
private theorem w1320BasePrime9358421 : Nat.Prime 9358421 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(293,1),(1597,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1320BasePrime2 | exact w1320BasePrime5 | exact w1320BasePrime293 | exact w1320BasePrime1597
  · decide +kernel
theorem w1320PrimeP : w1320P.Prime := w1320BasePrime9358421
theorem w1320PrimeQ : w1320Q.Prime :=
  companion_pair_pocklington w1320P 501 w1320Q w1320N 3 11606 w1320PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1320Window : intervalExcluded (w1320Q+1) w1320U :=
  prime_power_adjacent_window_both w1320Q 0 w1320P 500 w1320Q w1320U 2 10
    w1320PrimeQ w1320PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1320Complete : intervalExcluded 2 w1320U :=
  intervalExcluded_join _ _ _ _ w1319Complete w1320Window (by decide +kernel)
theorem gap_at_least_three_w1320 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1320U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1320Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1320PrimeQ
#print axioms w1320Window
#print axioms gap_at_least_three_w1320
end Erdos287
