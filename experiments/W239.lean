module
public import W238
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w239P : Nat := 23125127
def w239H : Nat := w239P^447
def w239N : Nat := 4*w239H
def w239Q : Nat := w239N-1
def w239U : Nat := 13590*(w239Q/5000)
private theorem w239BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w239BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w239BasePrime162853 : Nat.Prime 162853 := by norm_num
private theorem w239BasePrime23125127 : Nat.Prime 23125127 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(71,1),(162853,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w239BasePrime2 | exact w239BasePrime71 | exact w239BasePrime162853
  · decide +kernel
theorem w239PrimeP : w239P.Prime := w239BasePrime23125127
theorem w239PrimeQ : w239Q.Prime :=
  companion_pair_pocklington w239P 447 w239Q w239N 4 10938 w239PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w239Window : intervalExcluded (w239Q+1) w239U :=
  prime_power_adjacent_window_both w239Q 0 w239P 446 w239Q w239U 2 10
    w239PrimeQ w239PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w239Complete : intervalExcluded 2 w239U :=
  intervalExcluded_join _ _ _ _ w238Complete w239Window (by decide +kernel)
theorem gap_at_least_three_w239 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w239U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w239Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w239PrimeQ
#print axioms w239Window
#print axioms gap_at_least_three_w239
end Erdos287
