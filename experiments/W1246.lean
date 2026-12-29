module
public import W1245
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1246P : Nat := 4948057
def w1246H : Nat := w1246P^520
def w1246N : Nat := 2*w1246H
def w1246Q : Nat := w1246N-1
def w1246U : Nat := 13590*(w1246Q/5000)
private theorem w1246BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1246BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1246BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1246BasePrime3617 : Nat.Prime 3617 := by norm_num
private theorem w1246BasePrime4948057 : Nat.Prime 4948057 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,3),(3,2),(19,1),(3617,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1246BasePrime2 | exact w1246BasePrime3 | exact w1246BasePrime19 | exact w1246BasePrime3617
  · decide +kernel
theorem w1246PrimeP : w1246P.Prime := w1246BasePrime4948057
theorem w1246PrimeQ : w1246Q.Prime :=
  companion_pair_pocklington w1246P 520 w1246Q w1246N 5 11566 w1246PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1246Window : intervalExcluded (w1246Q+1) w1246U :=
  prime_power_adjacent_window_both w1246Q 0 w1246P 519 w1246Q w1246U 2 5
    w1246PrimeQ w1246PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1246Complete : intervalExcluded 2 w1246U :=
  intervalExcluded_join _ _ _ _ w1245Complete w1246Window (by decide +kernel)
theorem gap_at_least_three_w1246 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1246U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1246Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1246PrimeQ
#print axioms w1246Window
#print axioms gap_at_least_three_w1246
end Erdos287
