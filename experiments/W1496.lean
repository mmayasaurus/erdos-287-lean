module
public import W1495
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1496P : Nat := 13518173
def w1496H : Nat := w1496P^494
def w1496N : Nat := 4*w1496H
def w1496Q : Nat := w1496N+1
def w1496U : Nat := 13590*(w1496N/5000)
private theorem w1496BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1496BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1496BasePrime241 : Nat.Prime 241 := by norm_num
private theorem w1496BasePrime379 : Nat.Prime 379 := by norm_num
private theorem w1496BasePrime13518173 : Nat.Prime 13518173 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(37,1),(241,1),(379,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1496BasePrime2 | exact w1496BasePrime37 | exact w1496BasePrime241 | exact w1496BasePrime379
  · decide +kernel
theorem w1496PrimeP : w1496P.Prime := w1496BasePrime13518173
theorem w1496PrimeQ : w1496Q.Prime :=
  prime_power_pocklington_fast w1496P 494 w1496Q 2 w1496PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1496Window : intervalExcluded (w1496N+1) w1496U :=
  prime_power_adjacent_window w1496P 493 w1496Q w1496N w1496U 10 2
    w1496PrimeP w1496PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1496Complete : intervalExcluded 2 w1496U :=
  intervalExcluded_join _ _ _ _ w1495Complete w1496Window (by decide +kernel)
theorem gap_at_least_three_w1496 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1496U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1496Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1496PrimeQ
#print axioms w1496Window
#print axioms gap_at_least_three_w1496
end Erdos287
