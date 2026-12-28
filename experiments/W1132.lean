module
public import W1131
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1132P : Nat := 646107060449
def w1132H : Nat := w1132P^293
def w1132N : Nat := 2*w1132H
def w1132Q : Nat := w1132N+1
def w1132U : Nat := 13590*(w1132N/5000)
private theorem w1132BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1132BasePrime353 : Nat.Prime 353 := by norm_num
private theorem w1132BasePrime6203 : Nat.Prime 6203 := by norm_num
private theorem w1132BasePrime9221 : Nat.Prime 9221 := by norm_num
private theorem w1132BasePrime646107060449 : Nat.Prime 646107060449 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(353,1),(6203,1),(9221,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1132BasePrime2 | exact w1132BasePrime353 | exact w1132BasePrime6203 | exact w1132BasePrime9221
  · decide +kernel
theorem w1132PrimeP : w1132P.Prime := w1132BasePrime646107060449
theorem w1132PrimeQ : w1132Q.Prime :=
  prime_power_pocklington_fast w1132P 293 w1132Q 2 w1132PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1132Window : intervalExcluded (w1132N+1) w1132U :=
  prime_power_adjacent_window w1132P 292 w1132Q w1132N w1132U 5 2
    w1132PrimeP w1132PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1132Complete : intervalExcluded 2 w1132U :=
  intervalExcluded_join _ _ _ _ w1131Complete w1132Window (by decide +kernel)
theorem gap_at_least_three_w1132 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1132U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1132Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1132PrimeQ
#print axioms w1132Window
#print axioms gap_at_least_three_w1132
end Erdos287
