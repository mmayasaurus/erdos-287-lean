module
public import W1696
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1697P : Nat := 24626447
def w1697H : Nat := w1697P^482
def w1697N : Nat := 4*w1697H
def w1697Q : Nat := w1697N+1
def w1697U : Nat := 13590*(w1697N/5000)
private theorem w1697BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1697BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1697BasePrime947171 : Nat.Prime 947171 := by norm_num
private theorem w1697BasePrime24626447 : Nat.Prime 24626447 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(13,1),(947171,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1697BasePrime2 | exact w1697BasePrime13 | exact w1697BasePrime947171
  · decide +kernel
theorem w1697PrimeP : w1697P.Prime := w1697BasePrime24626447
theorem w1697PrimeQ : w1697Q.Prime :=
  prime_power_pocklington_fast w1697P 482 w1697Q 2 w1697PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1697Window : intervalExcluded (w1697N+1) w1697U :=
  prime_power_adjacent_window w1697P 481 w1697Q w1697N w1697U 10 2
    w1697PrimeP w1697PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1697Complete : intervalExcluded 2 w1697U :=
  intervalExcluded_join _ _ _ _ w1696Complete w1697Window (by decide +kernel)
theorem gap_at_least_three_w1697 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1697U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1697Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1697PrimeQ
#print axioms w1697Window
#print axioms gap_at_least_three_w1697
end Erdos287
