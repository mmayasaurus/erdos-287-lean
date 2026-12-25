module
public import W628
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w629P : Nat := 3368907599
def w629H : Nat := w629P^353
def w629N : Nat := 8*w629H
def w629Q : Nat := w629N+1
def w629U : Nat := 13590*(w629N/5000)
private theorem w629BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w629BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w629BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w629BasePrime1223 : Nat.Prime 1223 := by norm_num
private theorem w629BasePrime4799 : Nat.Prime 4799 := by norm_num
private theorem w629BasePrime3368907599 : Nat.Prime 3368907599 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(7,1),(41,1),(1223,1),(4799,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w629BasePrime2 | exact w629BasePrime7 | exact w629BasePrime41 | exact w629BasePrime1223 | exact w629BasePrime4799
  · decide +kernel
theorem w629PrimeP : w629P.Prime := w629BasePrime3368907599
theorem w629PrimeQ : w629Q.Prime :=
  prime_power_pocklington_fast w629P 353 w629Q 2 w629PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w629Window : intervalExcluded (w629N+1) w629U :=
  prime_power_adjacent_window w629P 352 w629Q w629N w629U 21 2
    w629PrimeP w629PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w629Complete : intervalExcluded 2 w629U :=
  intervalExcluded_join _ _ _ _ w628Complete w629Window (by decide +kernel)
theorem gap_at_least_three_w629 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w629U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w629Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w629PrimeQ
#print axioms w629Window
#print axioms gap_at_least_three_w629
end Erdos287
