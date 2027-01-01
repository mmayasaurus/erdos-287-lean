module
public import W1710
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1711P : Nat := 107383741
def w1711H : Nat := w1711P^444
def w1711N : Nat := 2*w1711H
def w1711Q : Nat := w1711N-1
def w1711U : Nat := 13590*(w1711Q/5000)
private theorem w1711BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1711BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1711BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1711BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w1711BasePrime21563 : Nat.Prime 21563 := by norm_num
private theorem w1711BasePrime107383741 : Nat.Prime 107383741 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(5,1),(83,1),(21563,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1711BasePrime2 | exact w1711BasePrime3 | exact w1711BasePrime5 | exact w1711BasePrime83 | exact w1711BasePrime21563
  · decide +kernel
theorem w1711PrimeP : w1711P.Prime := w1711BasePrime107383741
theorem w1711PrimeQ : w1711Q.Prime :=
  companion_pair_pocklington w1711P 444 w1711Q w1711N 9 11848 w1711PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1711Window : intervalExcluded (w1711Q+1) w1711U :=
  prime_power_adjacent_window_both w1711Q 0 w1711P 443 w1711Q w1711U 2 5
    w1711PrimeQ w1711PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1711Complete : intervalExcluded 2 w1711U :=
  intervalExcluded_join _ _ _ _ w1710Complete w1711Window (by decide +kernel)
theorem gap_at_least_three_w1711 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1711U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1711Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1711PrimeQ
#print axioms w1711Window
#print axioms gap_at_least_three_w1711
end Erdos287
