module
public import W552
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w553P : Nat := 388773137
def w553H : Nat := w553P^390
def w553N : Nat := 4*w553H
def w553Q : Nat := w553N+1
def w553U : Nat := 13590*(w553N/5000)
private theorem w553BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w553BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w553BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w553BasePrime75227 : Nat.Prime 75227 := by norm_num
private theorem w553BasePrime388773137 : Nat.Prime 388773137 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(17,1),(19,1),(75227,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w553BasePrime2 | exact w553BasePrime17 | exact w553BasePrime19 | exact w553BasePrime75227
  · decide +kernel
theorem w553PrimeP : w553P.Prime := w553BasePrime388773137
theorem w553PrimeQ : w553Q.Prime :=
  prime_power_pocklington_fast w553P 390 w553Q 2 w553PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w553Window : intervalExcluded (w553N+1) w553U :=
  prime_power_adjacent_window w553P 389 w553Q w553N w553U 10 2
    w553PrimeP w553PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w553Complete : intervalExcluded 2 w553U :=
  intervalExcluded_join _ _ _ _ w552Complete w553Window (by decide +kernel)
theorem gap_at_least_three_w553 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w553U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w553Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w553PrimeQ
#print axioms w553Window
#print axioms gap_at_least_three_w553
end Erdos287
