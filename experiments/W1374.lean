module
public import W1373
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1374P : Nat := 1954134047837
def w1374H : Nat := w1374P^285
def w1374N : Nat := 6*w1374H
def w1374Q : Nat := w1374N+1
def w1374U : Nat := 13590*(w1374N/5000)
private theorem w1374BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1374BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1374BasePrime2539 : Nat.Prime 2539 := by norm_num
private theorem w1374BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1374BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w1374BasePrime487 : Nat.Prime 487 := by norm_num
private theorem w1374BasePrime6634889 : Nat.Prime 6634889 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(13,1),(131,1),(487,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1374BasePrime2 | exact w1374BasePrime13 | exact w1374BasePrime131 | exact w1374BasePrime487
  · decide +kernel
private theorem w1374BasePrime1954134047837 : Nat.Prime 1954134047837 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(29,1),(2539,1),(6634889,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1374BasePrime2 | exact w1374BasePrime29 | exact w1374BasePrime2539 | exact w1374BasePrime6634889
  · decide +kernel
theorem w1374PrimeP : w1374P.Prime := w1374BasePrime1954134047837
theorem w1374PrimeQ : w1374Q.Prime :=
  prime_power_pocklington_fast w1374P 285 w1374Q 2 w1374PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1374Window : intervalExcluded (w1374N+1) w1374U :=
  prime_power_adjacent_window w1374P 284 w1374Q w1374N w1374U 16 2
    w1374PrimeP w1374PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1374Complete : intervalExcluded 2 w1374U :=
  intervalExcluded_join _ _ _ _ w1373Complete w1374Window (by decide +kernel)
theorem gap_at_least_three_w1374 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1374U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1374Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1374PrimeQ
#print axioms w1374Window
#print axioms gap_at_least_three_w1374
end Erdos287
