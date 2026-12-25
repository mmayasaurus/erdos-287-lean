module
public import W495
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w496P : Nat := 4961638611289
def w496H : Nat := w496P^263
def w496N : Nat := 10*w496H
def w496Q : Nat := w496N+1
def w496U : Nat := 13590*(w496N/5000)
private theorem w496BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w496BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w496BasePrime16273 : Nat.Prime 16273 := by norm_num
private theorem w496BasePrime705787 : Nat.Prime 705787 := by norm_num
private theorem w496BasePrime4234723 : Nat.Prime 4234723 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(705787,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w496BasePrime2 | exact w496BasePrime3 | exact w496BasePrime705787
  · decide +kernel
private theorem w496BasePrime4961638611289 : Nat.Prime 4961638611289 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,2),(16273,1),(4234723,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w496BasePrime2 | exact w496BasePrime3 | exact w496BasePrime16273 | exact w496BasePrime4234723
  · decide +kernel
theorem w496PrimeP : w496P.Prime := w496BasePrime4961638611289
theorem w496PrimeQ : w496Q.Prime :=
  prime_power_pocklington_fast w496P 263 w496Q 2 w496PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w496Window : intervalExcluded (w496N+1) w496U :=
  prime_power_adjacent_window w496P 262 w496Q w496N w496U 27 2
    w496PrimeP w496PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w496Complete : intervalExcluded 2 w496U :=
  intervalExcluded_join _ _ _ _ w495Complete w496Window (by decide +kernel)
theorem gap_at_least_three_w496 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w496U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w496Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w496PrimeQ
#print axioms w496Window
#print axioms gap_at_least_three_w496
end Erdos287
