module
public import W670
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w671P : Nat := 17821764239
def w671H : Nat := w671P^329
def w671N : Nat := 2*w671H
def w671Q : Nat := w671N+1
def w671U : Nat := 13590*(w671N/5000)
private theorem w671BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w671BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w671BasePrime1447 : Nat.Prime 1447 := by norm_num
private theorem w671BasePrime69193 : Nat.Prime 69193 := by norm_num
private theorem w671BasePrime17821764239 : Nat.Prime 17821764239 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(89,1),(1447,1),(69193,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w671BasePrime2 | exact w671BasePrime89 | exact w671BasePrime1447 | exact w671BasePrime69193
  · decide +kernel
theorem w671PrimeP : w671P.Prime := w671BasePrime17821764239
theorem w671PrimeQ : w671Q.Prime :=
  prime_power_pocklington_fast w671P 329 w671Q 2 w671PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w671Window : intervalExcluded (w671N+1) w671U :=
  prime_power_adjacent_window w671P 328 w671Q w671N w671U 5 2
    w671PrimeP w671PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w671Complete : intervalExcluded 2 w671U :=
  intervalExcluded_join _ _ _ _ w670Complete w671Window (by decide +kernel)
theorem gap_at_least_three_w671 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w671U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w671Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w671PrimeQ
#print axioms w671Window
#print axioms gap_at_least_three_w671
end Erdos287
