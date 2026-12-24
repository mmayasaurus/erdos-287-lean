module
public import W316
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w317P : Nat := 185978773
def w317H : Nat := w317P^400
def w317N : Nat := 2*w317H
def w317Q : Nat := w317N-1
def w317U : Nat := 13590*(w317Q/5000)
private theorem w317BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w317BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w317BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w317BasePrime738011 : Nat.Prime 738011 := by norm_num
private theorem w317BasePrime185978773 : Nat.Prime 185978773 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(7,1),(738011,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w317BasePrime2 | exact w317BasePrime3 | exact w317BasePrime7 | exact w317BasePrime738011
  · decide +kernel
theorem w317PrimeP : w317P.Prime := w317BasePrime185978773
theorem w317PrimeQ : w317Q.Prime :=
  companion_pair_pocklington w317P 400 w317Q w317N 21 10991 w317PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w317Window : intervalExcluded (w317Q+1) w317U :=
  prime_power_adjacent_window_both w317Q 0 w317P 399 w317Q w317U 2 5
    w317PrimeQ w317PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w317Complete : intervalExcluded 2 w317U :=
  intervalExcluded_join _ _ _ _ w316Complete w317Window (by decide +kernel)
theorem gap_at_least_three_w317 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w317U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w317Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w317PrimeQ
#print axioms w317Window
#print axioms gap_at_least_three_w317
end Erdos287
