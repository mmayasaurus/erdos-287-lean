module
public import W539
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w540P : Nat := 1352957
def w540H : Nat := w540P^546
def w540N : Nat := 2*w540H
def w540Q : Nat := w540N-1
def w540U : Nat := 13590*(w540Q/5000)
private theorem w540BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w540BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w540BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w540BasePrime317 : Nat.Prime 317 := by norm_num
private theorem w540BasePrime1352957 : Nat.Prime 1352957 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,1),(97,1),(317,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w540BasePrime2 | exact w540BasePrime11 | exact w540BasePrime97 | exact w540BasePrime317
  · decide +kernel
theorem w540PrimeP : w540P.Prime := w540BasePrime1352957
theorem w540PrimeQ : w540Q.Prime :=
  companion_pair_pocklington w540P 546 w540Q w540N 3 11123 w540PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w540Window : intervalExcluded (w540Q+1) w540U :=
  prime_power_adjacent_window_both w540Q 0 w540P 545 w540Q w540U 2 5
    w540PrimeQ w540PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w540Complete : intervalExcluded 2 w540U :=
  intervalExcluded_join _ _ _ _ w539Complete w540Window (by decide +kernel)
theorem gap_at_least_three_w540 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w540U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w540Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w540PrimeQ
#print axioms w540Window
#print axioms gap_at_least_three_w540
end Erdos287
