module
public import W1599
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1600P : Nat := 13927379
def w1600H : Nat := w1600P^496
def w1600N : Nat := 6*w1600H
def w1600Q : Nat := w1600N+1
def w1600U : Nat := 13590*(w1600N/5000)
private theorem w1600BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1600BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1600BasePrime95393 : Nat.Prime 95393 := by norm_num
private theorem w1600BasePrime13927379 : Nat.Prime 13927379 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(73,1),(95393,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1600BasePrime2 | exact w1600BasePrime73 | exact w1600BasePrime95393
  · decide +kernel
theorem w1600PrimeP : w1600P.Prime := w1600BasePrime13927379
theorem w1600PrimeQ : w1600Q.Prime :=
  prime_power_pocklington_fast w1600P 496 w1600Q 2 w1600PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1600Window : intervalExcluded (w1600N+1) w1600U :=
  prime_power_adjacent_window w1600P 495 w1600Q w1600N w1600U 16 2
    w1600PrimeP w1600PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1600Complete : intervalExcluded 2 w1600U :=
  intervalExcluded_join _ _ _ _ w1599Complete w1600Window (by decide +kernel)
theorem gap_at_least_three_w1600 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1600U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1600Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1600PrimeQ
#print axioms w1600Window
#print axioms gap_at_least_three_w1600
end Erdos287
