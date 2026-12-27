module
public import W1061
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1062P : Nat := 2050193
def w1062H : Nat := w1062P^546
def w1062N : Nat := 2*w1062H
def w1062Q : Nat := w1062N-1
def w1062U : Nat := 13590*(w1062Q/5000)
private theorem w1062BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1062BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1062BasePrime1321 : Nat.Prime 1321 := by norm_num
private theorem w1062BasePrime2050193 : Nat.Prime 2050193 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(97,1),(1321,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1062BasePrime2 | exact w1062BasePrime97 | exact w1062BasePrime1321
  · decide +kernel
theorem w1062PrimeP : w1062P.Prime := w1062BasePrime2050193
theorem w1062PrimeQ : w1062Q.Prime :=
  companion_pair_pocklington w1062P 546 w1062Q w1062N 3 11451 w1062PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1062Window : intervalExcluded (w1062Q+1) w1062U :=
  prime_power_adjacent_window_both w1062Q 0 w1062P 545 w1062Q w1062U 2 5
    w1062PrimeQ w1062PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1062Complete : intervalExcluded 2 w1062U :=
  intervalExcluded_join _ _ _ _ w1061Complete w1062Window (by decide +kernel)
theorem gap_at_least_three_w1062 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1062U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1062Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1062PrimeQ
#print axioms w1062Window
#print axioms gap_at_least_three_w1062
end Erdos287
