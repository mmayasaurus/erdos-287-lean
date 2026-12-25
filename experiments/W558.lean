module
public import W557
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w558P : Nat := 5891797
def w558H : Nat := w558P^495
def w558N : Nat := 4*w558H
def w558Q : Nat := w558N+1
def w558U : Nat := 13590*(w558N/5000)
private theorem w558BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w558BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w558BasePrime163661 : Nat.Prime 163661 := by norm_num
private theorem w558BasePrime5891797 : Nat.Prime 5891797 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(163661,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w558BasePrime2 | exact w558BasePrime3 | exact w558BasePrime163661
  · decide +kernel
theorem w558PrimeP : w558P.Prime := w558BasePrime5891797
theorem w558PrimeQ : w558Q.Prime :=
  prime_power_pocklington_fast w558P 495 w558Q 2 w558PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w558Window : intervalExcluded (w558N+1) w558U :=
  prime_power_adjacent_window w558P 494 w558Q w558N w558U 10 2
    w558PrimeP w558PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w558Complete : intervalExcluded 2 w558U :=
  intervalExcluded_join _ _ _ _ w557Complete w558Window (by decide +kernel)
theorem gap_at_least_three_w558 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w558U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w558Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w558PrimeQ
#print axioms w558Window
#print axioms gap_at_least_three_w558
end Erdos287
