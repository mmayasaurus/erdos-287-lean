module
public import W1193
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1194P : Nat := 2226989
def w1194H : Nat := w1194P^547
def w1194N : Nat := 2*w1194H
def w1194Q : Nat := w1194N+1
def w1194U : Nat := 13590*(w1194N/5000)
private theorem w1194BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1194BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1194BasePrime9127 : Nat.Prime 9127 := by norm_num
private theorem w1194BasePrime2226989 : Nat.Prime 2226989 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(61,1),(9127,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1194BasePrime2 | exact w1194BasePrime61 | exact w1194BasePrime9127
  · decide +kernel
theorem w1194PrimeP : w1194P.Prime := w1194BasePrime2226989
theorem w1194PrimeQ : w1194Q.Prime :=
  prime_power_pocklington_fast w1194P 547 w1194Q 2 w1194PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1194Window : intervalExcluded (w1194N+1) w1194U :=
  prime_power_adjacent_window w1194P 546 w1194Q w1194N w1194U 5 2
    w1194PrimeP w1194PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1194Complete : intervalExcluded 2 w1194U :=
  intervalExcluded_join _ _ _ _ w1193Complete w1194Window (by decide +kernel)
theorem gap_at_least_three_w1194 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1194U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1194Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1194PrimeQ
#print axioms w1194Window
#print axioms gap_at_least_three_w1194
end Erdos287
