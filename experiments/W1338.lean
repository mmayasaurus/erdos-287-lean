module
public import W1337
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1338P : Nat := 11925307
def w1338H : Nat := w1338P^494
def w1338N : Nat := 6*w1338H
def w1338Q : Nat := w1338N-1
def w1338U : Nat := 13590*(w1338Q/5000)
private theorem w1338BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1338BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1338BasePrime73613 : Nat.Prime 73613 := by norm_num
private theorem w1338BasePrime11925307 : Nat.Prime 11925307 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,4),(73613,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1338BasePrime2 | exact w1338BasePrime3 | exact w1338BasePrime73613
  · decide +kernel
theorem w1338PrimeP : w1338P.Prime := w1338BasePrime11925307
theorem w1338PrimeQ : w1338Q.Prime :=
  companion_pair_pocklington w1338P 494 w1338Q w1338N 3 11617 w1338PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1338Window : intervalExcluded (w1338Q+1) w1338U :=
  prime_power_adjacent_window_both w1338Q 0 w1338P 493 w1338Q w1338U 2 16
    w1338PrimeQ w1338PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1338Complete : intervalExcluded 2 w1338U :=
  intervalExcluded_join _ _ _ _ w1337Complete w1338Window (by decide +kernel)
theorem gap_at_least_three_w1338 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1338U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1338Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1338PrimeQ
#print axioms w1338Window
#print axioms gap_at_least_three_w1338
end Erdos287
