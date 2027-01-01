module
public import W1667
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1668P : Nat := 1399295129
def w1668H : Nat := w1668P^389
def w1668N : Nat := 2*w1668H
def w1668Q : Nat := w1668N+1
def w1668U : Nat := 13590*(w1668N/5000)
private theorem w1668BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1668BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1668BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1668BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1668BasePrime119557 : Nat.Prime 119557 := by norm_num
private theorem w1668BasePrime1399295129 : Nat.Prime 1399295129 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,3),(7,1),(11,1),(19,1),(119557,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1668BasePrime2 | exact w1668BasePrime7 | exact w1668BasePrime11 | exact w1668BasePrime19 | exact w1668BasePrime119557
  · decide +kernel
theorem w1668PrimeP : w1668P.Prime := w1668BasePrime1399295129
theorem w1668PrimeQ : w1668Q.Prime :=
  prime_power_pocklington_fast w1668P 389 w1668Q 2 w1668PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1668Window : intervalExcluded (w1668N+1) w1668U :=
  prime_power_adjacent_window w1668P 388 w1668Q w1668N w1668U 5 2
    w1668PrimeP w1668PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1668Complete : intervalExcluded 2 w1668U :=
  intervalExcluded_join _ _ _ _ w1667Complete w1668Window (by decide +kernel)
theorem gap_at_least_three_w1668 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1668U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1668Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1668PrimeQ
#print axioms w1668Window
#print axioms gap_at_least_three_w1668
end Erdos287
