module
public import W1557
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1558P : Nat := 7062812353
def w1558H : Nat := w1558P^359
def w1558N : Nat := 4*w1558H
def w1558Q : Nat := w1558N+1
def w1558U : Nat := 13590*(w1558N/5000)
private theorem w1558BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1558BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1558BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1558BasePrime269 : Nat.Prime 269 := by norm_num
private theorem w1558BasePrime577 : Nat.Prime 577 := by norm_num
private theorem w1558BasePrime7062812353 : Nat.Prime 7062812353 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,6),(3,2),(79,1),(269,1),(577,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1558BasePrime2 | exact w1558BasePrime3 | exact w1558BasePrime79 | exact w1558BasePrime269 | exact w1558BasePrime577
  · decide +kernel
theorem w1558PrimeP : w1558P.Prime := w1558BasePrime7062812353
theorem w1558PrimeQ : w1558Q.Prime :=
  prime_power_pocklington_fast w1558P 359 w1558Q 2 w1558PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1558Window : intervalExcluded (w1558N+1) w1558U :=
  prime_power_adjacent_window w1558P 358 w1558Q w1558N w1558U 10 2
    w1558PrimeP w1558PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1558Complete : intervalExcluded 2 w1558U :=
  intervalExcluded_join _ _ _ _ w1557Complete w1558Window (by decide +kernel)
theorem gap_at_least_three_w1558 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1558U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1558Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1558PrimeQ
#print axioms w1558Window
#print axioms gap_at_least_three_w1558
end Erdos287
