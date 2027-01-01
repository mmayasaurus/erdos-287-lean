module
public import W1715
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1716P : Nat := 36436117723669
def w1716H : Nat := w1716P^263
def w1716N : Nat := 10*w1716H
def w1716Q : Nat := w1716N+1
def w1716U : Nat := 13590*(w1716N/5000)
private theorem w1716BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1716BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1716BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1716BasePrime401 : Nat.Prime 401 := by norm_num
private theorem w1716BasePrime3797 : Nat.Prime 3797 := by norm_num
private theorem w1716BasePrime51133 : Nat.Prime 51133 := by norm_num
private theorem w1716BasePrime36436117723669 : Nat.Prime 36436117723669 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(13,1),(401,1),(3797,1),(51133,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1716BasePrime2 | exact w1716BasePrime3 | exact w1716BasePrime13 | exact w1716BasePrime401 | exact w1716BasePrime3797 | exact w1716BasePrime51133
  · decide +kernel
theorem w1716PrimeP : w1716P.Prime := w1716BasePrime36436117723669
theorem w1716PrimeQ : w1716Q.Prime :=
  prime_power_pocklington_fast w1716P 263 w1716Q 2 w1716PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1716Window : intervalExcluded (w1716N+1) w1716U :=
  prime_power_adjacent_window w1716P 262 w1716Q w1716N w1716U 27 2
    w1716PrimeP w1716PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1716Complete : intervalExcluded 2 w1716U :=
  intervalExcluded_join _ _ _ _ w1715Complete w1716Window (by decide +kernel)
theorem gap_at_least_three_w1716 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1716U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1716Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1716PrimeQ
#print axioms w1716Window
#print axioms gap_at_least_three_w1716
end Erdos287
