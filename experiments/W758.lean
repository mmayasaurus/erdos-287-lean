module
public import W757
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w758P : Nat := 4522079
def w758H : Nat := w758P^509
def w758N : Nat := 2*w758H
def w758Q : Nat := w758N+1
def w758U : Nat := 13590*(w758N/5000)
private theorem w758BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w758BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w758BasePrime205549 : Nat.Prime 205549 := by norm_num
private theorem w758BasePrime4522079 : Nat.Prime 4522079 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(11,1),(205549,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w758BasePrime2 | exact w758BasePrime11 | exact w758BasePrime205549
  · decide +kernel
theorem w758PrimeP : w758P.Prime := w758BasePrime4522079
theorem w758PrimeQ : w758Q.Prime :=
  prime_power_pocklington_fast w758P 509 w758Q 2 w758PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w758Window : intervalExcluded (w758N+1) w758U :=
  prime_power_adjacent_window w758P 508 w758Q w758N w758U 5 2
    w758PrimeP w758PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w758Complete : intervalExcluded 2 w758U :=
  intervalExcluded_join _ _ _ _ w757Complete w758Window (by decide +kernel)
theorem gap_at_least_three_w758 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w758U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w758Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w758PrimeQ
#print axioms w758Window
#print axioms gap_at_least_three_w758
end Erdos287
