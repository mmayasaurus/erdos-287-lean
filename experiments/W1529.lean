module
public import W1528
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1529P : Nat := 221084189
def w1529H : Nat := w1529P^423
def w1529N : Nat := 2*w1529H
def w1529Q : Nat := w1529N+1
def w1529U : Nat := 13590*(w1529N/5000)
private theorem w1529BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1529BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1529BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1529BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1529BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1529BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w1529BasePrime221084189 : Nat.Prime 221084189 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(23,1),(31,1),(67,1),(89,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1529BasePrime2 | exact w1529BasePrime13 | exact w1529BasePrime23 | exact w1529BasePrime31 | exact w1529BasePrime67 | exact w1529BasePrime89
  · decide +kernel
theorem w1529PrimeP : w1529P.Prime := w1529BasePrime221084189
theorem w1529PrimeQ : w1529Q.Prime :=
  prime_power_pocklington_fast w1529P 423 w1529Q 2 w1529PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1529Window : intervalExcluded (w1529N+1) w1529U :=
  prime_power_adjacent_window w1529P 422 w1529Q w1529N w1529U 5 2
    w1529PrimeP w1529PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1529Complete : intervalExcluded 2 w1529U :=
  intervalExcluded_join _ _ _ _ w1528Complete w1529Window (by decide +kernel)
theorem gap_at_least_three_w1529 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1529U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1529Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1529PrimeQ
#print axioms w1529Window
#print axioms gap_at_least_three_w1529
end Erdos287
