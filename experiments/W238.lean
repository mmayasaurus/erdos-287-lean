module
public import W237
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w238P : Nat := 53198063
def w238H : Nat := w238P^426
def w238N : Nat := 6*w238H
def w238Q : Nat := w238N-1
def w238U : Nat := 13590*(w238Q/5000)
private theorem w238BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w238BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w238BasePrime263 : Nat.Prime 263 := by norm_num
private theorem w238BasePrime5323 : Nat.Prime 5323 := by norm_num
private theorem w238BasePrime53198063 : Nat.Prime 53198063 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(19,1),(263,1),(5323,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w238BasePrime2 | exact w238BasePrime19 | exact w238BasePrime263 | exact w238BasePrime5323
  · decide +kernel
theorem w238PrimeP : w238P.Prime := w238BasePrime53198063
theorem w238PrimeQ : w238Q.Prime :=
  companion_pair_pocklington w238P 426 w238Q w238N 3 10937 w238PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w238Window : intervalExcluded (w238Q+1) w238U :=
  prime_power_adjacent_window_both w238Q 0 w238P 425 w238Q w238U 2 16
    w238PrimeQ w238PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w238Complete : intervalExcluded 2 w238U :=
  intervalExcluded_join _ _ _ _ w237Complete w238Window (by decide +kernel)
theorem gap_at_least_three_w238 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w238U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w238Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w238PrimeQ
#print axioms w238Window
#print axioms gap_at_least_three_w238
end Erdos287
