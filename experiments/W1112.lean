module
public import W1111
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1112P : Nat := 2989230776617
def w1112H : Nat := w1112P^277
def w1112N : Nat := 10*w1112H
def w1112Q : Nat := w1112N+1
def w1112U : Nat := 13590*(w1112N/5000)
private theorem w1112BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1112BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1112BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1112BasePrime199 : Nat.Prime 199 := by norm_num
private theorem w1112BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1112BasePrime91237 : Nat.Prime 91237 := by norm_num
private theorem w1112BasePrime44706131 : Nat.Prime 44706131 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(7,2),(91237,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1112BasePrime2 | exact w1112BasePrime5 | exact w1112BasePrime7 | exact w1112BasePrime91237
  · decide +kernel
private theorem w1112BasePrime89412263 : Nat.Prime 89412263 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(44706131,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1112BasePrime2 | exact w1112BasePrime44706131
  · decide +kernel
private theorem w1112BasePrime2989230776617 : Nat.Prime 2989230776617 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,3),(3,1),(7,1),(199,1),(89412263,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1112BasePrime2 | exact w1112BasePrime3 | exact w1112BasePrime7 | exact w1112BasePrime199 | exact w1112BasePrime89412263
  · decide +kernel
theorem w1112PrimeP : w1112P.Prime := w1112BasePrime2989230776617
theorem w1112PrimeQ : w1112Q.Prime :=
  prime_power_pocklington_fast w1112P 277 w1112Q 2 w1112PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1112Window : intervalExcluded (w1112N+1) w1112U :=
  prime_power_adjacent_window w1112P 276 w1112Q w1112N w1112U 27 2
    w1112PrimeP w1112PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1112Complete : intervalExcluded 2 w1112U :=
  intervalExcluded_join _ _ _ _ w1111Complete w1112Window (by decide +kernel)
theorem gap_at_least_three_w1112 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1112U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1112Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1112PrimeQ
#print axioms w1112Window
#print axioms gap_at_least_three_w1112
end Erdos287
