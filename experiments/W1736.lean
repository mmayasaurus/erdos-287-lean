module
public import W1735
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1736P : Nat := 24706391
def w1736H : Nat := w1736P^483
def w1736N : Nat := 6*w1736H
def w1736Q : Nat := w1736N+1
def w1736U : Nat := 13590*(w1736N/5000)
private theorem w1736BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1736BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1736BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1736BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1736BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1736BasePrime359 : Nat.Prime 359 := by norm_num
private theorem w1736BasePrime2470639 : Nat.Prime 2470639 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(31,1),(37,1),(359,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1736BasePrime2 | exact w1736BasePrime3 | exact w1736BasePrime31 | exact w1736BasePrime37 | exact w1736BasePrime359
  · decide +kernel
private theorem w1736BasePrime24706391 : Nat.Prime 24706391 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(5,1),(2470639,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1736BasePrime2 | exact w1736BasePrime5 | exact w1736BasePrime2470639
  · decide +kernel
theorem w1736PrimeP : w1736P.Prime := w1736BasePrime24706391
theorem w1736PrimeQ : w1736Q.Prime :=
  prime_power_pocklington_fast w1736P 483 w1736Q 2 w1736PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1736Window : intervalExcluded (w1736N+1) w1736U :=
  prime_power_adjacent_window w1736P 482 w1736Q w1736N w1736U 16 2
    w1736PrimeP w1736PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1736Complete : intervalExcluded 2 w1736U :=
  intervalExcluded_join _ _ _ _ w1735Complete w1736Window (by decide +kernel)
theorem gap_at_least_three_w1736 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1736U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1736Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1736PrimeQ
#print axioms w1736Window
#print axioms gap_at_least_three_w1736
end Erdos287
