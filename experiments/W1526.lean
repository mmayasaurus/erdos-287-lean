module
public import W1525
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1526P : Nat := 15376633
def w1526H : Nat := w1526P^491
def w1526N : Nat := 6*w1526H
def w1526Q : Nat := w1526N+1
def w1526U : Nat := 13590*(w1526N/5000)
private theorem w1526BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1526BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1526BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w1526BasePrime4243 : Nat.Prime 4243 := by norm_num
private theorem w1526BasePrime15376633 : Nat.Prime 15376633 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(151,1),(4243,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1526BasePrime2 | exact w1526BasePrime3 | exact w1526BasePrime151 | exact w1526BasePrime4243
  · decide +kernel
theorem w1526PrimeP : w1526P.Prime := w1526BasePrime15376633
theorem w1526PrimeQ : w1526Q.Prime :=
  prime_power_pocklington_fast w1526P 491 w1526Q 2 w1526PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1526Window : intervalExcluded (w1526N+1) w1526U :=
  prime_power_adjacent_window w1526P 490 w1526Q w1526N w1526U 16 2
    w1526PrimeP w1526PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1526Complete : intervalExcluded 2 w1526U :=
  intervalExcluded_join _ _ _ _ w1525Complete w1526Window (by decide +kernel)
theorem gap_at_least_three_w1526 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1526U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1526Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1526PrimeQ
#print axioms w1526Window
#print axioms gap_at_least_three_w1526
end Erdos287
