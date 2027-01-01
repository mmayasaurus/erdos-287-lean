module
public import W1709
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1710P : Nat := 4237153
def w1710H : Nat := w1710P^538
def w1710N : Nat := 4*w1710H
def w1710Q : Nat := w1710N+1
def w1710U : Nat := 13590*(w1710N/5000)
private theorem w1710BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1710BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1710BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1710BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1710BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w1710BasePrime4237153 : Nat.Prime 4237153 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,5),(3,1),(19,1),(23,1),(101,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1710BasePrime2 | exact w1710BasePrime3 | exact w1710BasePrime19 | exact w1710BasePrime23 | exact w1710BasePrime101
  · decide +kernel
theorem w1710PrimeP : w1710P.Prime := w1710BasePrime4237153
theorem w1710PrimeQ : w1710Q.Prime :=
  prime_power_pocklington_fast w1710P 538 w1710Q 2 w1710PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1710Window : intervalExcluded (w1710N+1) w1710U :=
  prime_power_adjacent_window w1710P 537 w1710Q w1710N w1710U 10 2
    w1710PrimeP w1710PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1710Complete : intervalExcluded 2 w1710U :=
  intervalExcluded_join _ _ _ _ w1709Complete w1710Window (by decide +kernel)
theorem gap_at_least_three_w1710 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1710U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1710Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1710PrimeQ
#print axioms w1710Window
#print axioms gap_at_least_three_w1710
end Erdos287
