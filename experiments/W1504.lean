module
public import W1503
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1504P : Nat := 40526808852821
def w1504H : Nat := w1504P^259
def w1504N : Nat := 2*w1504H
def w1504Q : Nat := w1504N+1
def w1504U : Nat := 13590*(w1504N/5000)
private theorem w1504BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1504BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1504BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1504BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1504BasePrime1483 : Nat.Prime 1483 := by norm_num
private theorem w1504BasePrime14177 : Nat.Prime 14177 := by norm_num
private theorem w1504BasePrime33218695781 : Nat.Prime 33218695781 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,1),(79,1),(1483,1),(14177,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1504BasePrime2 | exact w1504BasePrime5 | exact w1504BasePrime79 | exact w1504BasePrime1483 | exact w1504BasePrime14177
  · decide +kernel
private theorem w1504BasePrime40526808852821 : Nat.Prime 40526808852821 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=12) (factorization:=[(2,2),(5,1),(61,1),(33218695781,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1504BasePrime2 | exact w1504BasePrime5 | exact w1504BasePrime61 | exact w1504BasePrime33218695781
  · decide +kernel
theorem w1504PrimeP : w1504P.Prime := w1504BasePrime40526808852821
theorem w1504PrimeQ : w1504Q.Prime :=
  prime_power_pocklington_fast w1504P 259 w1504Q 2 w1504PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1504Window : intervalExcluded (w1504N+1) w1504U :=
  prime_power_adjacent_window w1504P 258 w1504Q w1504N w1504U 5 2
    w1504PrimeP w1504PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1504Complete : intervalExcluded 2 w1504U :=
  intervalExcluded_join _ _ _ _ w1503Complete w1504Window (by decide +kernel)
theorem gap_at_least_three_w1504 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1504U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1504Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1504PrimeQ
#print axioms w1504Window
#print axioms gap_at_least_three_w1504
end Erdos287
