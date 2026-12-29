module
public import W1312
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1313P : Nat := 12905539
def w1313H : Nat := w1313P^491
def w1313N : Nat := 2*w1313H
def w1313Q : Nat := w1313N-1
def w1313U : Nat := 13590*(w1313Q/5000)
private theorem w1313BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1313BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1313BasePrime358487 : Nat.Prime 358487 := by norm_num
private theorem w1313BasePrime2150923 : Nat.Prime 2150923 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(358487,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1313BasePrime2 | exact w1313BasePrime3 | exact w1313BasePrime358487
  · decide +kernel
private theorem w1313BasePrime12905539 : Nat.Prime 12905539 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(2150923,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1313BasePrime2 | exact w1313BasePrime3 | exact w1313BasePrime2150923
  · decide +kernel
theorem w1313PrimeP : w1313P.Prime := w1313BasePrime12905539
theorem w1313PrimeQ : w1313Q.Prime :=
  companion_pair_pocklington w1313P 491 w1313Q w1313N 3 11601 w1313PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1313Window : intervalExcluded (w1313Q+1) w1313U :=
  prime_power_adjacent_window_both w1313Q 0 w1313P 490 w1313Q w1313U 2 5
    w1313PrimeQ w1313PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1313Complete : intervalExcluded 2 w1313U :=
  intervalExcluded_join _ _ _ _ w1312Complete w1313Window (by decide +kernel)
theorem gap_at_least_three_w1313 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1313U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1313Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1313PrimeQ
#print axioms w1313Window
#print axioms gap_at_least_three_w1313
end Erdos287
