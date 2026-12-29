module
public import W1294
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1295P : Nat := 21326413
def w1295H : Nat := w1295P^476
def w1295N : Nat := 2*w1295H
def w1295Q : Nat := w1295N-1
def w1295U : Nat := 13590*(w1295Q/5000)
private theorem w1295BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1295BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1295BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1295BasePrime25031 : Nat.Prime 25031 := by norm_num
private theorem w1295BasePrime21326413 : Nat.Prime 21326413 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(71,1),(25031,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1295BasePrime2 | exact w1295BasePrime3 | exact w1295BasePrime71 | exact w1295BasePrime25031
  · decide +kernel
theorem w1295PrimeP : w1295P.Prime := w1295BasePrime21326413
theorem w1295PrimeQ : w1295Q.Prime :=
  companion_pair_pocklington w1295P 476 w1295Q w1295N 5 11591 w1295PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1295Window : intervalExcluded (w1295Q+1) w1295U :=
  prime_power_adjacent_window_both w1295Q 0 w1295P 475 w1295Q w1295U 2 5
    w1295PrimeQ w1295PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1295Complete : intervalExcluded 2 w1295U :=
  intervalExcluded_join _ _ _ _ w1294Complete w1295Window (by decide +kernel)
theorem gap_at_least_three_w1295 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1295U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1295Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1295PrimeQ
#print axioms w1295Window
#print axioms gap_at_least_three_w1295
end Erdos287
