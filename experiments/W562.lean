module
public import W561
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w562P : Nat := 109117997
def w562H : Nat := w562P^417
def w562N : Nat := 6*w562H
def w562Q : Nat := w562N-1
def w562U : Nat := 13590*(w562Q/5000)
private theorem w562BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w562BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w562BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w562BasePrime116579 : Nat.Prime 116579 := by norm_num
private theorem w562BasePrime2098423 : Nat.Prime 2098423 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(3,2),(116579,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w562BasePrime2 | exact w562BasePrime3 | exact w562BasePrime116579
  · decide +kernel
private theorem w562BasePrime109117997 : Nat.Prime 109117997 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(2098423,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w562BasePrime2 | exact w562BasePrime13 | exact w562BasePrime2098423
  · decide +kernel
theorem w562PrimeP : w562P.Prime := w562BasePrime109117997
theorem w562PrimeQ : w562Q.Prime :=
  companion_pair_pocklington w562P 417 w562Q w562N 4 11139 w562PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w562Window : intervalExcluded (w562Q+1) w562U :=
  prime_power_adjacent_window_both w562Q 0 w562P 416 w562Q w562U 2 16
    w562PrimeQ w562PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w562Complete : intervalExcluded 2 w562U :=
  intervalExcluded_join _ _ _ _ w561Complete w562Window (by decide +kernel)
theorem gap_at_least_three_w562 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w562U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w562Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w562PrimeQ
#print axioms w562Window
#print axioms gap_at_least_three_w562
end Erdos287
