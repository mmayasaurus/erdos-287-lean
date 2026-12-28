module
public import W1179
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1180P : Nat := 15236017
def w1180H : Nat := w1180P^483
def w1180N : Nat := 6*w1180H
def w1180Q : Nat := w1180N+1
def w1180U : Nat := 13590*(w1180N/5000)
private theorem w1180BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1180BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1180BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1180BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w1180BasePrime15236017 : Nat.Prime 15236017 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,4),(3,1),(53,2),(113,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1180BasePrime2 | exact w1180BasePrime3 | exact w1180BasePrime53 | exact w1180BasePrime113
  · decide +kernel
theorem w1180PrimeP : w1180P.Prime := w1180BasePrime15236017
theorem w1180PrimeQ : w1180Q.Prime :=
  prime_power_pocklington_fast w1180P 483 w1180Q 2 w1180PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1180Window : intervalExcluded (w1180N+1) w1180U :=
  prime_power_adjacent_window w1180P 482 w1180Q w1180N w1180U 16 2
    w1180PrimeP w1180PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1180Complete : intervalExcluded 2 w1180U :=
  intervalExcluded_join _ _ _ _ w1179Complete w1180Window (by decide +kernel)
theorem gap_at_least_three_w1180 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1180U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1180Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1180PrimeQ
#print axioms w1180Window
#print axioms gap_at_least_three_w1180
end Erdos287
