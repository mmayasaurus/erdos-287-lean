module
public import W1412
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1413P : Nat := 467673079
def w1413H : Nat := w1413P^405
def w1413N : Nat := 4*w1413H
def w1413Q : Nat := w1413N+1
def w1413U : Nat := 13590*(w1413N/5000)
private theorem w1413BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1413BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1413BasePrime6521 : Nat.Prime 6521 := by norm_num
private theorem w1413BasePrime11953 : Nat.Prime 11953 := by norm_num
private theorem w1413BasePrime467673079 : Nat.Prime 467673079 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(3,1),(6521,1),(11953,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1413BasePrime2 | exact w1413BasePrime3 | exact w1413BasePrime6521 | exact w1413BasePrime11953
  · decide +kernel
theorem w1413PrimeP : w1413P.Prime := w1413BasePrime467673079
theorem w1413PrimeQ : w1413Q.Prime :=
  prime_power_pocklington_fast w1413P 405 w1413Q 2 w1413PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1413Window : intervalExcluded (w1413N+1) w1413U :=
  prime_power_adjacent_window w1413P 404 w1413Q w1413N w1413U 10 2
    w1413PrimeP w1413PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1413Complete : intervalExcluded 2 w1413U :=
  intervalExcluded_join _ _ _ _ w1412Complete w1413Window (by decide +kernel)
theorem gap_at_least_three_w1413 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1413U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1413Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1413PrimeQ
#print axioms w1413Window
#print axioms gap_at_least_three_w1413
end Erdos287
