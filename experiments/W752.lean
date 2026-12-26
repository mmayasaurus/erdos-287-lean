module
public import W751
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w752P : Nat := 253055273
def w752H : Nat := w752P^403
def w752N : Nat := 6*w752H
def w752Q : Nat := w752N-1
def w752U : Nat := 13590*(w752Q/5000)
private theorem w752BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w752BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w752BasePrime290201 : Nat.Prime 290201 := by norm_num
private theorem w752BasePrime253055273 : Nat.Prime 253055273 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(109,1),(290201,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w752BasePrime2 | exact w752BasePrime109 | exact w752BasePrime290201
  · decide +kernel
theorem w752PrimeP : w752P.Prime := w752BasePrime253055273
theorem w752PrimeQ : w752Q.Prime :=
  companion_pair_pocklington w752P 403 w752Q w752N 4 11254 w752PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w752Window : intervalExcluded (w752Q+1) w752U :=
  prime_power_adjacent_window_both w752Q 0 w752P 402 w752Q w752U 2 16
    w752PrimeQ w752PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w752Complete : intervalExcluded 2 w752U :=
  intervalExcluded_join _ _ _ _ w751Complete w752Window (by decide +kernel)
theorem gap_at_least_three_w752 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w752U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w752Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w752PrimeQ
#print axioms w752Window
#print axioms gap_at_least_three_w752
end Erdos287
