module
public import W1002
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1003P : Nat := 7647949
def w1003H : Nat := w1003P^499
def w1003N : Nat := 4*w1003H
def w1003Q : Nat := w1003N+1
def w1003U : Nat := 13590*(w1003N/5000)
private theorem w1003BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1003BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1003BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1003BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1003BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1003BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w1003BasePrime7647949 : Nat.Prime 7647949 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(7,1),(11,1),(31,1),(89,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1003BasePrime2 | exact w1003BasePrime3 | exact w1003BasePrime7 | exact w1003BasePrime11 | exact w1003BasePrime31 | exact w1003BasePrime89
  · decide +kernel
theorem w1003PrimeP : w1003P.Prime := w1003BasePrime7647949
theorem w1003PrimeQ : w1003Q.Prime :=
  prime_power_pocklington_fast w1003P 499 w1003Q 2 w1003PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1003Window : intervalExcluded (w1003N+1) w1003U :=
  prime_power_adjacent_window w1003P 498 w1003Q w1003N w1003U 10 2
    w1003PrimeP w1003PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1003Complete : intervalExcluded 2 w1003U :=
  intervalExcluded_join _ _ _ _ w1002Complete w1003Window (by decide +kernel)
theorem gap_at_least_three_w1003 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1003U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1003Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1003PrimeQ
#print axioms w1003Window
#print axioms gap_at_least_three_w1003
end Erdos287
