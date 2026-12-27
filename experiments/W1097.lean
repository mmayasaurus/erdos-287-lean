module
public import W1096
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1097P : Nat := 452970377
def w1097H : Nat := w1097P^399
def w1097N : Nat := 2*w1097H
def w1097Q : Nat := w1097N+1
def w1097U : Nat := 13590*(w1097N/5000)
private theorem w1097BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1097BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1097BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w1097BasePrime8969 : Nat.Prime 8969 := by norm_num
private theorem w1097BasePrime452970377 : Nat.Prime 452970377 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(59,1),(107,1),(8969,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1097BasePrime2 | exact w1097BasePrime59 | exact w1097BasePrime107 | exact w1097BasePrime8969
  · decide +kernel
theorem w1097PrimeP : w1097P.Prime := w1097BasePrime452970377
theorem w1097PrimeQ : w1097Q.Prime :=
  prime_power_pocklington_fast w1097P 399 w1097Q 2 w1097PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1097Window : intervalExcluded (w1097N+1) w1097U :=
  prime_power_adjacent_window w1097P 398 w1097Q w1097N w1097U 5 2
    w1097PrimeP w1097PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1097Complete : intervalExcluded 2 w1097U :=
  intervalExcluded_join _ _ _ _ w1096Complete w1097Window (by decide +kernel)
theorem gap_at_least_three_w1097 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1097U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1097Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1097PrimeQ
#print axioms w1097Window
#print axioms gap_at_least_three_w1097
end Erdos287
