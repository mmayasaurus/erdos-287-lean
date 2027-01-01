module
public import W1705
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1706P : Nat := 7481468903
def w1706H : Nat := w1706P^361
def w1706N : Nat := 2*w1706H
def w1706Q : Nat := w1706N+1
def w1706U : Nat := 13590*(w1706N/5000)
private theorem w1706BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1706BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1706BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1706BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1706BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1706BasePrime1579 : Nat.Prime 1579 := by norm_num
private theorem w1706BasePrime2785357 : Nat.Prime 2785357 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(7,2),(1579,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1706BasePrime2 | exact w1706BasePrime3 | exact w1706BasePrime7 | exact w1706BasePrime1579
  · decide +kernel
private theorem w1706BasePrime7481468903 : Nat.Prime 7481468903 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(17,1),(79,1),(2785357,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1706BasePrime2 | exact w1706BasePrime17 | exact w1706BasePrime79 | exact w1706BasePrime2785357
  · decide +kernel
theorem w1706PrimeP : w1706P.Prime := w1706BasePrime7481468903
theorem w1706PrimeQ : w1706Q.Prime :=
  prime_power_pocklington_fast w1706P 361 w1706Q 2 w1706PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1706Window : intervalExcluded (w1706N+1) w1706U :=
  prime_power_adjacent_window w1706P 360 w1706Q w1706N w1706U 5 2
    w1706PrimeP w1706PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1706Complete : intervalExcluded 2 w1706U :=
  intervalExcluded_join _ _ _ _ w1705Complete w1706Window (by decide +kernel)
theorem gap_at_least_three_w1706 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1706U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1706Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1706PrimeQ
#print axioms w1706Window
#print axioms gap_at_least_three_w1706
end Erdos287
