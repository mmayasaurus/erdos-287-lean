module
public import W1009
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1010P : Nat := 34719494189
def w1010H : Nat := w1010P^326
def w1010N : Nat := 6*w1010H
def w1010Q : Nat := w1010N+1
def w1010U : Nat := 13590*(w1010N/5000)
private theorem w1010BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1010BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1010BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w1010BasePrime20149 : Nat.Prime 20149 := by norm_num
private theorem w1010BasePrime1289537 : Nat.Prime 1289537 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,6),(20149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1010BasePrime2 | exact w1010BasePrime20149
  · decide +kernel
private theorem w1010BasePrime34719494189 : Nat.Prime 34719494189 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(53,1),(127,1),(1289537,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1010BasePrime2 | exact w1010BasePrime53 | exact w1010BasePrime127 | exact w1010BasePrime1289537
  · decide +kernel
theorem w1010PrimeP : w1010P.Prime := w1010BasePrime34719494189
theorem w1010PrimeQ : w1010Q.Prime :=
  prime_power_pocklington_fast w1010P 326 w1010Q 2 w1010PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1010Window : intervalExcluded (w1010N+1) w1010U :=
  prime_power_adjacent_window w1010P 325 w1010Q w1010N w1010U 16 2
    w1010PrimeP w1010PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1010Complete : intervalExcluded 2 w1010U :=
  intervalExcluded_join _ _ _ _ w1009Complete w1010Window (by decide +kernel)
theorem gap_at_least_three_w1010 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1010U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1010Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1010PrimeQ
#print axioms w1010Window
#print axioms gap_at_least_three_w1010
end Erdos287
