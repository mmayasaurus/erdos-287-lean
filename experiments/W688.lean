module
public import W687
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w688P : Nat := 2381376923
def w688H : Nat := w688P^360
def w688N : Nat := 2*w688H
def w688Q : Nat := w688N-1
def w688U : Nat := 13590*(w688Q/5000)
private theorem w688BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w688BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w688BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w688BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w688BasePrime207799 : Nat.Prime 207799 := by norm_num
private theorem w688BasePrime6233971 : Nat.Prime 6233971 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(207799,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w688BasePrime2 | exact w688BasePrime3 | exact w688BasePrime5 | exact w688BasePrime207799
  · decide +kernel
private theorem w688BasePrime2381376923 : Nat.Prime 2381376923 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(191,1),(6233971,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w688BasePrime2 | exact w688BasePrime191 | exact w688BasePrime6233971
  · decide +kernel
theorem w688PrimeP : w688P.Prime := w688BasePrime2381376923
theorem w688PrimeQ : w688Q.Prime :=
  companion_pair_pocklington w688P 360 w688Q w688N 21 11216 w688PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w688Window : intervalExcluded (w688Q+1) w688U :=
  prime_power_adjacent_window_both w688Q 0 w688P 359 w688Q w688U 2 5
    w688PrimeQ w688PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w688Complete : intervalExcluded 2 w688U :=
  intervalExcluded_join _ _ _ _ w687Complete w688Window (by decide +kernel)
theorem gap_at_least_three_w688 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w688U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w688Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w688PrimeQ
#print axioms w688Window
#print axioms gap_at_least_three_w688
end Erdos287
