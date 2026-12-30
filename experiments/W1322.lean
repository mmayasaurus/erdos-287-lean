module
public import W1321
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1322P : Nat := 127167583
def w1322H : Nat := w1322P^431
def w1322N : Nat := 4*w1322H
def w1322Q : Nat := w1322N+1
def w1322U : Nat := 13590*(w1322N/5000)
private theorem w1322BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1322BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1322BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1322BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1322BasePrime12853 : Nat.Prime 12853 := by norm_num
private theorem w1322BasePrime127167583 : Nat.Prime 127167583 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(17,1),(97,1),(12853,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1322BasePrime2 | exact w1322BasePrime3 | exact w1322BasePrime17 | exact w1322BasePrime97 | exact w1322BasePrime12853
  · decide +kernel
theorem w1322PrimeP : w1322P.Prime := w1322BasePrime127167583
theorem w1322PrimeQ : w1322Q.Prime :=
  prime_power_pocklington_fast w1322P 431 w1322Q 2 w1322PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1322Window : intervalExcluded (w1322N+1) w1322U :=
  prime_power_adjacent_window w1322P 430 w1322Q w1322N w1322U 10 2
    w1322PrimeP w1322PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1322Complete : intervalExcluded 2 w1322U :=
  intervalExcluded_join _ _ _ _ w1321Complete w1322Window (by decide +kernel)
theorem gap_at_least_three_w1322 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1322U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1322Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1322PrimeQ
#print axioms w1322Window
#print axioms gap_at_least_three_w1322
end Erdos287
