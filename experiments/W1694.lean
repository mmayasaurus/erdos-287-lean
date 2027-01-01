module
public import W1693
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1694P : Nat := 53286049
def w1694H : Nat := w1694P^461
def w1694N : Nat := 4*w1694H
def w1694Q : Nat := w1694N+1
def w1694U : Nat := 13590*(w1694N/5000)
private theorem w1694BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1694BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1694BasePrime185021 : Nat.Prime 185021 := by norm_num
private theorem w1694BasePrime53286049 : Nat.Prime 53286049 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,5),(3,2),(185021,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1694BasePrime2 | exact w1694BasePrime3 | exact w1694BasePrime185021
  · decide +kernel
theorem w1694PrimeP : w1694P.Prime := w1694BasePrime53286049
theorem w1694PrimeQ : w1694Q.Prime :=
  prime_power_pocklington_fast w1694P 461 w1694Q 2 w1694PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1694Window : intervalExcluded (w1694N+1) w1694U :=
  prime_power_adjacent_window w1694P 460 w1694Q w1694N w1694U 10 2
    w1694PrimeP w1694PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1694Complete : intervalExcluded 2 w1694U :=
  intervalExcluded_join _ _ _ _ w1693Complete w1694Window (by decide +kernel)
theorem gap_at_least_three_w1694 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1694U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1694Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1694PrimeQ
#print axioms w1694Window
#print axioms gap_at_least_three_w1694
end Erdos287
