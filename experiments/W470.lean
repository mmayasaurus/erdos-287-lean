module
public import W469
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w470P : Nat := 24437264531
def w470H : Nat := w470P^321
def w470N : Nat := 4*w470H
def w470Q : Nat := w470N-1
def w470U : Nat := 13590*(w470Q/5000)
private theorem w470BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w470BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w470BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w470BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w470BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w470BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w470BasePrime18401 : Nat.Prime 18401 := by norm_num
private theorem w470BasePrime58183963 : Nat.Prime 58183963 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(17,1),(31,1),(18401,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w470BasePrime2 | exact w470BasePrime3 | exact w470BasePrime17 | exact w470BasePrime31 | exact w470BasePrime18401
  · decide +kernel
private theorem w470BasePrime349103779 : Nat.Prime 349103779 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(58183963,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w470BasePrime2 | exact w470BasePrime3 | exact w470BasePrime58183963
  · decide +kernel
private theorem w470BasePrime24437264531 : Nat.Prime 24437264531 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(7,1),(349103779,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w470BasePrime2 | exact w470BasePrime5 | exact w470BasePrime7 | exact w470BasePrime349103779
  · decide +kernel
theorem w470PrimeP : w470P.Prime := w470BasePrime24437264531
theorem w470PrimeQ : w470Q.Prime :=
  companion_pair_pocklington w470P 321 w470Q w470N 3 11081 w470PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w470Window : intervalExcluded (w470Q+1) w470U :=
  prime_power_adjacent_window_both w470Q 0 w470P 320 w470Q w470U 2 10
    w470PrimeQ w470PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w470Complete : intervalExcluded 2 w470U :=
  intervalExcluded_join _ _ _ _ w469Complete w470Window (by decide +kernel)
theorem gap_at_least_three_w470 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w470U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w470Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w470PrimeQ
#print axioms w470Window
#print axioms gap_at_least_three_w470
end Erdos287
