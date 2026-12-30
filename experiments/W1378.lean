module
public import W1377
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1378P : Nat := 56064511333
def w1378H : Nat := w1378P^326
def w1378N : Nat := 4*w1378H
def w1378Q : Nat := w1378N+1
def w1378U : Nat := 13590*(w1378N/5000)
private theorem w1378BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1378BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1378BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w1378BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1378BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1378BasePrime461 : Nat.Prime 461 := by norm_num
private theorem w1378BasePrime15119879 : Nat.Prime 15119879 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(23,2),(31,1),(461,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1378BasePrime2 | exact w1378BasePrime23 | exact w1378BasePrime31 | exact w1378BasePrime461
  · decide +kernel
private theorem w1378BasePrime56064511333 : Nat.Prime 56064511333 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(103,1),(15119879,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1378BasePrime2 | exact w1378BasePrime3 | exact w1378BasePrime103 | exact w1378BasePrime15119879
  · decide +kernel
theorem w1378PrimeP : w1378P.Prime := w1378BasePrime56064511333
theorem w1378PrimeQ : w1378Q.Prime :=
  prime_power_pocklington_fast w1378P 326 w1378Q 2 w1378PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1378Window : intervalExcluded (w1378N+1) w1378U :=
  prime_power_adjacent_window w1378P 325 w1378Q w1378N w1378U 10 2
    w1378PrimeP w1378PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1378Complete : intervalExcluded 2 w1378U :=
  intervalExcluded_join _ _ _ _ w1377Complete w1378Window (by decide +kernel)
theorem gap_at_least_three_w1378 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1378U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1378Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1378PrimeQ
#print axioms w1378Window
#print axioms gap_at_least_three_w1378
end Erdos287
