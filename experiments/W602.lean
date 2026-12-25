module
public import W601
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w602P : Nat := 48383617
def w602H : Nat := w602P^437
def w602N : Nat := 6*w602H
def w602Q : Nat := w602N-1
def w602U : Nat := 13590*(w602Q/5000)
private theorem w602BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w602BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w602BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w602BasePrime773 : Nat.Prime 773 := by norm_num
private theorem w602BasePrime48383617 : Nat.Prime 48383617 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,7),(3,1),(163,1),(773,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w602BasePrime2 | exact w602BasePrime3 | exact w602BasePrime163 | exact w602BasePrime773
  · decide +kernel
theorem w602PrimeP : w602P.Prime := w602BasePrime48383617
theorem w602PrimeQ : w602Q.Prime :=
  companion_pair_pocklington w602P 437 w602Q w602N 4 11160 w602PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w602Window : intervalExcluded (w602Q+1) w602U :=
  prime_power_adjacent_window_both w602Q 0 w602P 436 w602Q w602U 2 16
    w602PrimeQ w602PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w602Complete : intervalExcluded 2 w602U :=
  intervalExcluded_join _ _ _ _ w601Complete w602Window (by decide +kernel)
theorem gap_at_least_three_w602 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w602U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w602Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w602PrimeQ
#print axioms w602Window
#print axioms gap_at_least_three_w602
end Erdos287
