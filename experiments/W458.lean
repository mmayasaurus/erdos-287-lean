module
public import W457
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w458P : Nat := 1208957
def w458H : Nat := w458P^548
def w458N : Nat := 2*w458H
def w458Q : Nat := w458N-1
def w458U : Nat := 13590*(w458Q/5000)
private theorem w458BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w458BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w458BasePrime43177 : Nat.Prime 43177 := by norm_num
private theorem w458BasePrime1208957 : Nat.Prime 1208957 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(43177,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w458BasePrime2 | exact w458BasePrime7 | exact w458BasePrime43177
  · decide +kernel
theorem w458PrimeP : w458P.Prime := w458BasePrime1208957
theorem w458PrimeQ : w458Q.Prime :=
  companion_pair_pocklington w458P 548 w458Q w458N 11 11075 w458PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w458Window : intervalExcluded (w458Q+1) w458U :=
  prime_power_adjacent_window_both w458Q 0 w458P 547 w458Q w458U 2 5
    w458PrimeQ w458PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w458Complete : intervalExcluded 2 w458U :=
  intervalExcluded_join _ _ _ _ w457Complete w458Window (by decide +kernel)
theorem gap_at_least_three_w458 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w458U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w458Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w458PrimeQ
#print axioms w458Window
#print axioms gap_at_least_three_w458
end Erdos287
