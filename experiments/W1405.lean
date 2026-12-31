module
public import W1404
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1405P : Nat := 771719381
def w1405H : Nat := w1405P^395
def w1405N : Nat := 2*w1405H
def w1405Q : Nat := w1405N+1
def w1405U : Nat := 13590*(w1405N/5000)
private theorem w1405BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1405BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1405BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1405BasePrime65179 : Nat.Prime 65179 := by norm_num
private theorem w1405BasePrime38585969 : Nat.Prime 38585969 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(37,1),(65179,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1405BasePrime2 | exact w1405BasePrime37 | exact w1405BasePrime65179
  · decide +kernel
private theorem w1405BasePrime771719381 : Nat.Prime 771719381 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(38585969,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1405BasePrime2 | exact w1405BasePrime5 | exact w1405BasePrime38585969
  · decide +kernel
theorem w1405PrimeP : w1405P.Prime := w1405BasePrime771719381
theorem w1405PrimeQ : w1405Q.Prime :=
  prime_power_pocklington_fast w1405P 395 w1405Q 2 w1405PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1405Window : intervalExcluded (w1405N+1) w1405U :=
  prime_power_adjacent_window w1405P 394 w1405Q w1405N w1405U 5 2
    w1405PrimeP w1405PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1405Complete : intervalExcluded 2 w1405U :=
  intervalExcluded_join _ _ _ _ w1404Complete w1405Window (by decide +kernel)
theorem gap_at_least_three_w1405 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1405U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1405Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1405PrimeQ
#print axioms w1405Window
#print axioms gap_at_least_three_w1405
end Erdos287
