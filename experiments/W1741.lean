module
public import W1740
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1741P : Nat := 3765320227
def w1741H : Nat := w1741P^373
def w1741N : Nat := 6*w1741H
def w1741Q : Nat := w1741N+1
def w1741U : Nat := 13590*(w1741N/5000)
private theorem w1741BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1741BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1741BasePrime401 : Nat.Prime 401 := by norm_num
private theorem w1741BasePrime521657 : Nat.Prime 521657 := by norm_num
private theorem w1741BasePrime3765320227 : Nat.Prime 3765320227 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(401,1),(521657,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1741BasePrime2 | exact w1741BasePrime3 | exact w1741BasePrime401 | exact w1741BasePrime521657
  · decide +kernel
theorem w1741PrimeP : w1741P.Prime := w1741BasePrime3765320227
theorem w1741PrimeQ : w1741Q.Prime :=
  prime_power_pocklington_fast w1741P 373 w1741Q 2 w1741PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1741Window : intervalExcluded (w1741N+1) w1741U :=
  prime_power_adjacent_window w1741P 372 w1741Q w1741N w1741U 16 2
    w1741PrimeP w1741PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1741Complete : intervalExcluded 2 w1741U :=
  intervalExcluded_join _ _ _ _ w1740Complete w1741Window (by decide +kernel)
theorem gap_at_least_three_w1741 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1741U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1741Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1741PrimeQ
#print axioms w1741Window
#print axioms gap_at_least_three_w1741
end Erdos287
