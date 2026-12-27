module
public import W992
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w993P : Nat := 149435479
def w993H : Nat := w993P^420
def w993N : Nat := 2*w993H
def w993Q : Nat := w993N-1
def w993U : Nat := 13590*(w993Q/5000)
private theorem w993BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w993BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w993BasePrime1877 : Nat.Prime 1877 := by norm_num
private theorem w993BasePrime4423 : Nat.Prime 4423 := by norm_num
private theorem w993BasePrime149435479 : Nat.Prime 149435479 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(1877,1),(4423,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w993BasePrime2 | exact w993BasePrime3 | exact w993BasePrime1877 | exact w993BasePrime4423
  · decide +kernel
theorem w993PrimeP : w993P.Prime := w993BasePrime149435479
theorem w993PrimeQ : w993Q.Prime :=
  companion_pair_pocklington w993P 420 w993Q w993N 17 11408 w993PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w993Window : intervalExcluded (w993Q+1) w993U :=
  prime_power_adjacent_window_both w993Q 0 w993P 419 w993Q w993U 2 5
    w993PrimeQ w993PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w993Complete : intervalExcluded 2 w993U :=
  intervalExcluded_join _ _ _ _ w992Complete w993Window (by decide +kernel)
theorem gap_at_least_three_w993 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w993U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w993Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w993PrimeQ
#print axioms w993Window
#print axioms gap_at_least_three_w993
end Erdos287
