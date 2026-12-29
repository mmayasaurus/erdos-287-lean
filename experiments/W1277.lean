module
public import W1276
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1277P : Nat := 158763919
def w1277H : Nat := w1277P^425
def w1277N : Nat := 4*w1277H
def w1277Q : Nat := w1277N+1
def w1277U : Nat := 13590*(w1277N/5000)
private theorem w1277BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1277BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1277BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1277BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w1277BasePrime859 : Nat.Prime 859 := by norm_num
private theorem w1277BasePrime1556509 : Nat.Prime 1556509 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(151,1),(859,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1277BasePrime2 | exact w1277BasePrime3 | exact w1277BasePrime151 | exact w1277BasePrime859
  · decide +kernel
private theorem w1277BasePrime158763919 : Nat.Prime 158763919 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(17,1),(1556509,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1277BasePrime2 | exact w1277BasePrime3 | exact w1277BasePrime17 | exact w1277BasePrime1556509
  · decide +kernel
theorem w1277PrimeP : w1277P.Prime := w1277BasePrime158763919
theorem w1277PrimeQ : w1277Q.Prime :=
  prime_power_pocklington_fast w1277P 425 w1277Q 2 w1277PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1277Window : intervalExcluded (w1277N+1) w1277U :=
  prime_power_adjacent_window w1277P 424 w1277Q w1277N w1277U 10 2
    w1277PrimeP w1277PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1277Complete : intervalExcluded 2 w1277U :=
  intervalExcluded_join _ _ _ _ w1276Complete w1277Window (by decide +kernel)
theorem gap_at_least_three_w1277 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1277U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1277Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1277PrimeQ
#print axioms w1277Window
#print axioms gap_at_least_three_w1277
end Erdos287
