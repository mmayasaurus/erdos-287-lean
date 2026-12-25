module
public import W649
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w650P : Nat := 1776209955841
def w650H : Nat := w650P^275
def w650N : Nat := 6*w650H
def w650Q : Nat := w650N+1
def w650U : Nat := 13590*(w650N/5000)
private theorem w650BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w650BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w650BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w650BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w650BasePrime85091 : Nat.Prime 85091 := by norm_num
private theorem w650BasePrime1776209955841 : Nat.Prime 1776209955841 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,10),(3,3),(5,1),(151,1),(85091,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w650BasePrime2 | exact w650BasePrime3 | exact w650BasePrime5 | exact w650BasePrime151 | exact w650BasePrime85091
  · decide +kernel
theorem w650PrimeP : w650P.Prime := w650BasePrime1776209955841
theorem w650PrimeQ : w650Q.Prime :=
  prime_power_pocklington_fast w650P 275 w650Q 2 w650PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w650Window : intervalExcluded (w650N+1) w650U :=
  prime_power_adjacent_window w650P 274 w650Q w650N w650U 16 2
    w650PrimeP w650PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w650Complete : intervalExcluded 2 w650U :=
  intervalExcluded_join _ _ _ _ w649Complete w650Window (by decide +kernel)
theorem gap_at_least_three_w650 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w650U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w650Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w650PrimeQ
#print axioms w650Window
#print axioms gap_at_least_three_w650
end Erdos287
