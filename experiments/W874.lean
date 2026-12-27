module
public import W873
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w874P : Nat := 318300821
def w874H : Nat := w874P^401
def w874N : Nat := 2*w874H
def w874Q : Nat := w874N+1
def w874U : Nat := 13590*(w874N/5000)
private theorem w874BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w874BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w874BasePrime99469 : Nat.Prime 99469 := by norm_num
private theorem w874BasePrime15915041 : Nat.Prime 15915041 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,5),(5,1),(99469,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w874BasePrime2 | exact w874BasePrime5 | exact w874BasePrime99469
  · decide +kernel
private theorem w874BasePrime318300821 : Nat.Prime 318300821 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(5,1),(15915041,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w874BasePrime2 | exact w874BasePrime5 | exact w874BasePrime15915041
  · decide +kernel
theorem w874PrimeP : w874P.Prime := w874BasePrime318300821
theorem w874PrimeQ : w874Q.Prime :=
  prime_power_pocklington_fast w874P 401 w874Q 2 w874PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w874Window : intervalExcluded (w874N+1) w874U :=
  prime_power_adjacent_window w874P 400 w874Q w874N w874U 5 2
    w874PrimeP w874PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w874Complete : intervalExcluded 2 w874U :=
  intervalExcluded_join _ _ _ _ w873Complete w874Window (by decide +kernel)
theorem gap_at_least_three_w874 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w874U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w874Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w874PrimeQ
#print axioms w874Window
#print axioms gap_at_least_three_w874
end Erdos287
