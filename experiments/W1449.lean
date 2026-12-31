module
public import W1448
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1449P : Nat := 8038578497
def w1449H : Nat := w1449P^355
def w1449N : Nat := 2*w1449H
def w1449Q : Nat := w1449N+1
def w1449U : Nat := 13590*(w1449N/5000)
private theorem w1449BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1449BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1449BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1449BasePrime134191 : Nat.Prime 134191 := by norm_num
private theorem w1449BasePrime9661753 : Nat.Prime 9661753 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(134191,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1449BasePrime2 | exact w1449BasePrime3 | exact w1449BasePrime134191
  · decide +kernel
private theorem w1449BasePrime8038578497 : Nat.Prime 8038578497 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,6),(13,1),(9661753,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1449BasePrime2 | exact w1449BasePrime13 | exact w1449BasePrime9661753
  · decide +kernel
theorem w1449PrimeP : w1449P.Prime := w1449BasePrime8038578497
theorem w1449PrimeQ : w1449Q.Prime :=
  prime_power_pocklington_fast w1449P 355 w1449Q 2 w1449PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1449Window : intervalExcluded (w1449N+1) w1449U :=
  prime_power_adjacent_window w1449P 354 w1449Q w1449N w1449U 5 2
    w1449PrimeP w1449PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1449Complete : intervalExcluded 2 w1449U :=
  intervalExcluded_join _ _ _ _ w1448Complete w1449Window (by decide +kernel)
theorem gap_at_least_three_w1449 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1449U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1449Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1449PrimeQ
#print axioms w1449Window
#print axioms gap_at_least_three_w1449
end Erdos287
