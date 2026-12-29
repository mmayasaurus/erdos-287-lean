module
public import W1235
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1236P : Nat := 27030946704473
def w1236H : Nat := w1236P^259
def w1236N : Nat := 8*w1236H
def w1236Q : Nat := w1236N+1
def w1236U : Nat := 13590*(w1236N/5000)
private theorem w1236BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1236BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1236BasePrime733 : Nat.Prime 733 := by norm_num
private theorem w1236BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1236BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1236BasePrime607 : Nat.Prime 607 := by norm_num
private theorem w1236BasePrime5503 : Nat.Prime 5503 := by norm_num
private theorem w1236BasePrime100209631 : Nat.Prime 100209631 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(607,1),(5503,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1236BasePrime2 | exact w1236BasePrime3 | exact w1236BasePrime5 | exact w1236BasePrime607 | exact w1236BasePrime5503
  · decide +kernel
private theorem w1236BasePrime3378868338059 : Nat.Prime 3378868338059 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(23,1),(733,1),(100209631,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1236BasePrime2 | exact w1236BasePrime23 | exact w1236BasePrime733 | exact w1236BasePrime100209631
  · decide +kernel
private theorem w1236BasePrime27030946704473 : Nat.Prime 27030946704473 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(3378868338059,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1236BasePrime2 | exact w1236BasePrime3378868338059
  · decide +kernel
theorem w1236PrimeP : w1236P.Prime := w1236BasePrime27030946704473
theorem w1236PrimeQ : w1236Q.Prime :=
  prime_power_pocklington_fast w1236P 259 w1236Q 2 w1236PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1236Window : intervalExcluded (w1236N+1) w1236U :=
  prime_power_adjacent_window w1236P 258 w1236Q w1236N w1236U 21 2
    w1236PrimeP w1236PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1236Complete : intervalExcluded 2 w1236U :=
  intervalExcluded_join _ _ _ _ w1235Complete w1236Window (by decide +kernel)
theorem gap_at_least_three_w1236 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1236U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1236Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1236PrimeQ
#print axioms w1236Window
#print axioms gap_at_least_three_w1236
end Erdos287
