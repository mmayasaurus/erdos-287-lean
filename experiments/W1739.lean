module
public import W1738
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1739P : Nat := 8094587
def w1739H : Nat := w1739P^517
def w1739N : Nat := 6*w1739H
def w1739Q : Nat := w1739N+1
def w1739U : Nat := 13590*(w1739N/5000)
private theorem w1739BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1739BasePrime401 : Nat.Prime 401 := by norm_num
private theorem w1739BasePrime10093 : Nat.Prime 10093 := by norm_num
private theorem w1739BasePrime8094587 : Nat.Prime 8094587 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(401,1),(10093,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1739BasePrime2 | exact w1739BasePrime401 | exact w1739BasePrime10093
  · decide +kernel
theorem w1739PrimeP : w1739P.Prime := w1739BasePrime8094587
theorem w1739PrimeQ : w1739Q.Prime :=
  prime_power_pocklington_fast w1739P 517 w1739Q 2 w1739PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1739Window : intervalExcluded (w1739N+1) w1739U :=
  prime_power_adjacent_window w1739P 516 w1739Q w1739N w1739U 16 2
    w1739PrimeP w1739PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1739Complete : intervalExcluded 2 w1739U :=
  intervalExcluded_join _ _ _ _ w1738Complete w1739Window (by decide +kernel)
theorem gap_at_least_three_w1739 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1739U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1739Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1739PrimeQ
#print axioms w1739Window
#print axioms gap_at_least_three_w1739
end Erdos287
