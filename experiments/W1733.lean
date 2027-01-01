module
public import W1732
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1733P : Nat := 73094341
def w1733H : Nat := w1733P^454
def w1733N : Nat := 6*w1733H
def w1733Q : Nat := w1733N+1
def w1733U : Nat := 13590*(w1733N/5000)
private theorem w1733BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1733BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1733BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1733BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1733BasePrime110749 : Nat.Prime 110749 := by norm_num
private theorem w1733BasePrime73094341 : Nat.Prime 73094341 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(5,1),(11,1),(110749,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1733BasePrime2 | exact w1733BasePrime3 | exact w1733BasePrime5 | exact w1733BasePrime11 | exact w1733BasePrime110749
  · decide +kernel
theorem w1733PrimeP : w1733P.Prime := w1733BasePrime73094341
theorem w1733PrimeQ : w1733Q.Prime :=
  prime_power_pocklington_fast w1733P 454 w1733Q 2 w1733PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1733Window : intervalExcluded (w1733N+1) w1733U :=
  prime_power_adjacent_window w1733P 453 w1733Q w1733N w1733U 16 2
    w1733PrimeP w1733PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1733Complete : intervalExcluded 2 w1733U :=
  intervalExcluded_join _ _ _ _ w1732Complete w1733Window (by decide +kernel)
theorem gap_at_least_three_w1733 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1733U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1733Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1733PrimeQ
#print axioms w1733Window
#print axioms gap_at_least_three_w1733
end Erdos287
