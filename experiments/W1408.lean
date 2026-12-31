module
public import W1407
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1408P : Nat := 24638177
def w1408H : Nat := w1408P^475
def w1408N : Nat := 2*w1408H
def w1408Q : Nat := w1408N+1
def w1408U : Nat := 13590*(w1408N/5000)
private theorem w1408BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1408BasePrime769943 : Nat.Prime 769943 := by norm_num
private theorem w1408BasePrime24638177 : Nat.Prime 24638177 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(769943,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1408BasePrime2 | exact w1408BasePrime769943
  · decide +kernel
theorem w1408PrimeP : w1408P.Prime := w1408BasePrime24638177
theorem w1408PrimeQ : w1408Q.Prime :=
  prime_power_pocklington_fast w1408P 475 w1408Q 2 w1408PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1408Window : intervalExcluded (w1408N+1) w1408U :=
  prime_power_adjacent_window w1408P 474 w1408Q w1408N w1408U 5 2
    w1408PrimeP w1408PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1408Complete : intervalExcluded 2 w1408U :=
  intervalExcluded_join _ _ _ _ w1407Complete w1408Window (by decide +kernel)
theorem gap_at_least_three_w1408 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1408U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1408Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1408PrimeQ
#print axioms w1408Window
#print axioms gap_at_least_three_w1408
end Erdos287
