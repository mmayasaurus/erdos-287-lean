module
public import W398
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w399P : Nat := 1273285369
def w399H : Nat := w399P^365
def w399N : Nat := 2*w399H
def w399Q : Nat := w399N-1
def w399U : Nat := 13590*(w399Q/5000)
private theorem w399BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w399BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w399BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w399BasePrime379 : Nat.Prime 379 := by norm_num
private theorem w399BasePrime1609 : Nat.Prime 1609 := by norm_num
private theorem w399BasePrime1273285369 : Nat.Prime 1273285369 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,2),(29,1),(379,1),(1609,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w399BasePrime2 | exact w399BasePrime3 | exact w399BasePrime29 | exact w399BasePrime379 | exact w399BasePrime1609
  · decide +kernel
theorem w399PrimeP : w399P.Prime := w399BasePrime1273285369
theorem w399PrimeQ : w399Q.Prime :=
  companion_pair_pocklington w399P 365 w399Q w399N 3 11042 w399PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w399Window : intervalExcluded (w399Q+1) w399U :=
  prime_power_adjacent_window_both w399Q 0 w399P 364 w399Q w399U 2 5
    w399PrimeQ w399PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w399Complete : intervalExcluded 2 w399U :=
  intervalExcluded_join _ _ _ _ w398Complete w399Window (by decide +kernel)
theorem gap_at_least_three_w399 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w399U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w399Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w399PrimeQ
#print axioms w399Window
#print axioms gap_at_least_three_w399
end Erdos287
