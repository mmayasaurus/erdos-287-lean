module
public import W1197
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1198P : Nat := 9100937
def w1198H : Nat := w1198P^499
def w1198N : Nat := 6*w1198H
def w1198Q : Nat := w1198N+1
def w1198U : Nat := 13590*(w1198N/5000)
private theorem w1198BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1198BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1198BasePrime87509 : Nat.Prime 87509 := by norm_num
private theorem w1198BasePrime9100937 : Nat.Prime 9100937 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(13,1),(87509,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1198BasePrime2 | exact w1198BasePrime13 | exact w1198BasePrime87509
  · decide +kernel
theorem w1198PrimeP : w1198P.Prime := w1198BasePrime9100937
theorem w1198PrimeQ : w1198Q.Prime :=
  prime_power_pocklington_fast w1198P 499 w1198Q 2 w1198PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1198Window : intervalExcluded (w1198N+1) w1198U :=
  prime_power_adjacent_window w1198P 498 w1198Q w1198N w1198U 16 2
    w1198PrimeP w1198PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1198Complete : intervalExcluded 2 w1198U :=
  intervalExcluded_join _ _ _ _ w1197Complete w1198Window (by decide +kernel)
theorem gap_at_least_three_w1198 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1198U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1198Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1198PrimeQ
#print axioms w1198Window
#print axioms gap_at_least_three_w1198
end Erdos287
