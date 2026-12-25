module
public import W609
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w610P : Nat := 319395075653
def w610H : Nat := w610P^292
def w610N : Nat := 8*w610H
def w610Q : Nat := w610N-1
def w610U : Nat := 13590*(w610Q/5000)
private theorem w610BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w610BasePrime281581 : Nat.Prime 281581 := by norm_num
private theorem w610BasePrime283573 : Nat.Prime 283573 := by norm_num
private theorem w610BasePrime319395075653 : Nat.Prime 319395075653 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(281581,1),(283573,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w610BasePrime2 | exact w610BasePrime281581 | exact w610BasePrime283573
  · decide +kernel
theorem w610PrimeP : w610P.Prime := w610BasePrime319395075653
theorem w610PrimeQ : w610Q.Prime :=
  companion_pair_pocklington w610P 292 w610Q w610N 3 11164 w610PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w610Window : intervalExcluded (w610Q+1) w610U :=
  prime_power_adjacent_window_both w610Q 0 w610P 291 w610Q w610U 2 21
    w610PrimeQ w610PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w610Complete : intervalExcluded 2 w610U :=
  intervalExcluded_join _ _ _ _ w609Complete w610Window (by decide +kernel)
theorem gap_at_least_three_w610 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w610U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w610Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w610PrimeQ
#print axioms w610Window
#print axioms gap_at_least_three_w610
end Erdos287
