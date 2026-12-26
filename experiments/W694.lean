module
public import W693
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w694P : Nat := 453742483
def w694H : Nat := w694P^390
def w694N : Nat := 6*w694H
def w694Q : Nat := w694N-1
def w694U : Nat := 13590*(w694Q/5000)
private theorem w694BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w694BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w694BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w694BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w694BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w694BasePrime3287989 : Nat.Prime 3287989 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,2),(11,1),(19,2),(23,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w694BasePrime2 | exact w694BasePrime3 | exact w694BasePrime11 | exact w694BasePrime19 | exact w694BasePrime23
  · decide +kernel
private theorem w694BasePrime453742483 : Nat.Prime 453742483 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(23,1),(3287989,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w694BasePrime2 | exact w694BasePrime3 | exact w694BasePrime23 | exact w694BasePrime3287989
  · decide +kernel
theorem w694PrimeP : w694P.Prime := w694BasePrime453742483
theorem w694PrimeQ : w694Q.Prime :=
  companion_pair_pocklington w694P 390 w694Q w694N 3 11219 w694PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w694Window : intervalExcluded (w694Q+1) w694U :=
  prime_power_adjacent_window_both w694Q 0 w694P 389 w694Q w694U 2 16
    w694PrimeQ w694PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w694Complete : intervalExcluded 2 w694U :=
  intervalExcluded_join _ _ _ _ w693Complete w694Window (by decide +kernel)
theorem gap_at_least_three_w694 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w694U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w694Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w694PrimeQ
#print axioms w694Window
#print axioms gap_at_least_three_w694
end Erdos287
