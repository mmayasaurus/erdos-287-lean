module
public import W1429
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1430P : Nat := 23203610579
def w1430H : Nat := w1430P^339
def w1430N : Nat := 2*w1430H
def w1430Q : Nat := w1430N+1
def w1430U : Nat := 13590*(w1430N/5000)
private theorem w1430BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1430BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1430BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1430BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1430BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w1430BasePrime40519 : Nat.Prime 40519 := by norm_num
private theorem w1430BasePrime610621331 : Nat.Prime 610621331 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(11,1),(137,1),(40519,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1430BasePrime2 | exact w1430BasePrime5 | exact w1430BasePrime11 | exact w1430BasePrime137 | exact w1430BasePrime40519
  · decide +kernel
private theorem w1430BasePrime23203610579 : Nat.Prime 23203610579 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(19,1),(610621331,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1430BasePrime2 | exact w1430BasePrime19 | exact w1430BasePrime610621331
  · decide +kernel
theorem w1430PrimeP : w1430P.Prime := w1430BasePrime23203610579
theorem w1430PrimeQ : w1430Q.Prime :=
  prime_power_pocklington_fast w1430P 339 w1430Q 2 w1430PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1430Window : intervalExcluded (w1430N+1) w1430U :=
  prime_power_adjacent_window w1430P 338 w1430Q w1430N w1430U 5 2
    w1430PrimeP w1430PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1430Complete : intervalExcluded 2 w1430U :=
  intervalExcluded_join _ _ _ _ w1429Complete w1430Window (by decide +kernel)
theorem gap_at_least_three_w1430 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1430U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1430Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1430PrimeQ
#print axioms w1430Window
#print axioms gap_at_least_three_w1430
end Erdos287
