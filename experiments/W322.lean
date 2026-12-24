module
public import W321
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w322P : Nat := 598211063
def w322H : Nat := w322P^377
def w322N : Nat := 2*w322H
def w322Q : Nat := w322N+1
def w322U : Nat := 13590*(w322N/5000)
private theorem w322BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w322BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w322BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w322BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w322BasePrime3359 : Nat.Prime 3359 := by norm_num
private theorem w322BasePrime17594443 : Nat.Prime 17594443 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(97,1),(3359,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w322BasePrime2 | exact w322BasePrime3 | exact w322BasePrime97 | exact w322BasePrime3359
  · decide +kernel
private theorem w322BasePrime598211063 : Nat.Prime 598211063 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(17,1),(17594443,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w322BasePrime2 | exact w322BasePrime17 | exact w322BasePrime17594443
  · decide +kernel
theorem w322PrimeP : w322P.Prime := w322BasePrime598211063
theorem w322PrimeQ : w322Q.Prime :=
  prime_power_pocklington_fast w322P 377 w322Q 2 w322PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w322Window : intervalExcluded (w322N+1) w322U :=
  prime_power_adjacent_window w322P 376 w322Q w322N w322U 5 2
    w322PrimeP w322PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w322Complete : intervalExcluded 2 w322U :=
  intervalExcluded_join _ _ _ _ w321Complete w322Window (by decide +kernel)
theorem gap_at_least_three_w322 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w322U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w322Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w322PrimeQ
#print axioms w322Window
#print axioms gap_at_least_three_w322
end Erdos287
