module
public import W1434
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1435P : Nat := 17060209
def w1435H : Nat := w1435P^486
def w1435N : Nat := 2*w1435H
def w1435Q : Nat := w1435N-1
def w1435U : Nat := 13590*(w1435Q/5000)
private theorem w1435BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1435BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1435BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1435BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1435BasePrime409 : Nat.Prime 409 := by norm_num
private theorem w1435BasePrime17060209 : Nat.Prime 17060209 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,4),(3,1),(11,1),(79,1),(409,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1435BasePrime2 | exact w1435BasePrime3 | exact w1435BasePrime11 | exact w1435BasePrime79 | exact w1435BasePrime409
  · decide +kernel
theorem w1435PrimeP : w1435P.Prime := w1435BasePrime17060209
theorem w1435PrimeQ : w1435Q.Prime :=
  companion_pair_pocklington w1435P 486 w1435Q w1435N 15 11678 w1435PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1435Window : intervalExcluded (w1435Q+1) w1435U :=
  prime_power_adjacent_window_both w1435Q 0 w1435P 485 w1435Q w1435U 2 5
    w1435PrimeQ w1435PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1435Complete : intervalExcluded 2 w1435U :=
  intervalExcluded_join _ _ _ _ w1434Complete w1435Window (by decide +kernel)
theorem gap_at_least_three_w1435 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1435U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1435Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1435PrimeQ
#print axioms w1435Window
#print axioms gap_at_least_three_w1435
end Erdos287
