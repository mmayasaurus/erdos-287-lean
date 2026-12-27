module
public import W1001
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1002P : Nat := 438241853807
def w1002H : Nat := w1002P^295
def w1002N : Nat := 6*w1002H
def w1002Q : Nat := w1002N+1
def w1002U : Nat := 13590*(w1002N/5000)
private theorem w1002BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1002BasePrime5651 : Nat.Prime 5651 := by norm_num
private theorem w1002BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1002BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1002BasePrime10771 : Nat.Prime 10771 := by norm_num
private theorem w1002BasePrime19387801 : Nat.Prime 19387801 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,3),(3,2),(5,2),(10771,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1002BasePrime2 | exact w1002BasePrime3 | exact w1002BasePrime5 | exact w1002BasePrime10771
  · decide +kernel
private theorem w1002BasePrime219120926903 : Nat.Prime 219120926903 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(5651,1),(19387801,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1002BasePrime2 | exact w1002BasePrime5651 | exact w1002BasePrime19387801
  · decide +kernel
private theorem w1002BasePrime438241853807 : Nat.Prime 438241853807 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(219120926903,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1002BasePrime2 | exact w1002BasePrime219120926903
  · decide +kernel
theorem w1002PrimeP : w1002P.Prime := w1002BasePrime438241853807
theorem w1002PrimeQ : w1002Q.Prime :=
  prime_power_pocklington_fast w1002P 295 w1002Q 2 w1002PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1002Window : intervalExcluded (w1002N+1) w1002U :=
  prime_power_adjacent_window w1002P 294 w1002Q w1002N w1002U 16 2
    w1002PrimeP w1002PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1002Complete : intervalExcluded 2 w1002U :=
  intervalExcluded_join _ _ _ _ w1001Complete w1002Window (by decide +kernel)
theorem gap_at_least_three_w1002 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1002U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1002Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1002PrimeQ
#print axioms w1002Window
#print axioms gap_at_least_three_w1002
end Erdos287
