module
public import W1527
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1528P : Nat := 66943025783
def w1528H : Nat := w1528P^326
def w1528N : Nat := 4*w1528H
def w1528Q : Nat := w1528N+1
def w1528U : Nat := 13590*(w1528N/5000)
private theorem w1528BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1528BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1528BasePrime251 : Nat.Prime 251 := by norm_num
private theorem w1528BasePrime490267 : Nat.Prime 490267 := by norm_num
private theorem w1528BasePrime7844273 : Nat.Prime 7844273 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(490267,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1528BasePrime2 | exact w1528BasePrime490267
  · decide +kernel
private theorem w1528BasePrime66943025783 : Nat.Prime 66943025783 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(17,1),(251,1),(7844273,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1528BasePrime2 | exact w1528BasePrime17 | exact w1528BasePrime251 | exact w1528BasePrime7844273
  · decide +kernel
theorem w1528PrimeP : w1528P.Prime := w1528BasePrime66943025783
theorem w1528PrimeQ : w1528Q.Prime :=
  prime_power_pocklington_fast w1528P 326 w1528Q 2 w1528PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1528Window : intervalExcluded (w1528N+1) w1528U :=
  prime_power_adjacent_window w1528P 325 w1528Q w1528N w1528U 10 2
    w1528PrimeP w1528PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1528Complete : intervalExcluded 2 w1528U :=
  intervalExcluded_join _ _ _ _ w1527Complete w1528Window (by decide +kernel)
theorem gap_at_least_three_w1528 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1528U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1528Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1528PrimeQ
#print axioms w1528Window
#print axioms gap_at_least_three_w1528
end Erdos287
