module
public import W619
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w620P : Nat := 2318106017
def w620H : Nat := w620P^359
def w620N : Nat := 2*w620H
def w620Q : Nat := w620N+1
def w620U : Nat := 13590*(w620N/5000)
private theorem w620BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w620BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w620BasePrime375341 : Nat.Prime 375341 := by norm_num
private theorem w620BasePrime2318106017 : Nat.Prime 2318106017 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(193,1),(375341,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w620BasePrime2 | exact w620BasePrime193 | exact w620BasePrime375341
  · decide +kernel
theorem w620PrimeP : w620P.Prime := w620BasePrime2318106017
theorem w620PrimeQ : w620Q.Prime :=
  prime_power_pocklington_fast w620P 359 w620Q 2 w620PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w620Window : intervalExcluded (w620N+1) w620U :=
  prime_power_adjacent_window w620P 358 w620Q w620N w620U 5 2
    w620PrimeP w620PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w620Complete : intervalExcluded 2 w620U :=
  intervalExcluded_join _ _ _ _ w619Complete w620Window (by decide +kernel)
theorem gap_at_least_three_w620 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w620U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w620Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w620PrimeQ
#print axioms w620Window
#print axioms gap_at_least_three_w620
end Erdos287
