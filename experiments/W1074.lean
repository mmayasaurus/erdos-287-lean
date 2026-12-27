module
public import W1073
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1074P : Nat := 71857421
def w1074H : Nat := w1074P^439
def w1074N : Nat := 6*w1074H
def w1074Q : Nat := w1074N+1
def w1074U : Nat := 13590*(w1074N/5000)
private theorem w1074BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1074BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1074BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1074BasePrime87631 : Nat.Prime 87631 := by norm_num
private theorem w1074BasePrime71857421 : Nat.Prime 71857421 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,1),(41,1),(87631,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1074BasePrime2 | exact w1074BasePrime5 | exact w1074BasePrime41 | exact w1074BasePrime87631
  · decide +kernel
theorem w1074PrimeP : w1074P.Prime := w1074BasePrime71857421
theorem w1074PrimeQ : w1074Q.Prime :=
  prime_power_pocklington_fast w1074P 439 w1074Q 2 w1074PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1074Window : intervalExcluded (w1074N+1) w1074U :=
  prime_power_adjacent_window w1074P 438 w1074Q w1074N w1074U 16 2
    w1074PrimeP w1074PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1074Complete : intervalExcluded 2 w1074U :=
  intervalExcluded_join _ _ _ _ w1073Complete w1074Window (by decide +kernel)
theorem gap_at_least_three_w1074 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1074U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1074Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1074PrimeQ
#print axioms w1074Window
#print axioms gap_at_least_three_w1074
end Erdos287
