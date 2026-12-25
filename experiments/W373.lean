module
public import W372
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w373P : Nat := 11603338332889
def w373H : Nat := w373P^254
def w373N : Nat := 10*w373H
def w373Q : Nat := w373N+1
def w373U : Nat := 13590*(w373N/5000)
private theorem w373BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w373BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w373BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w373BasePrime3547 : Nat.Prime 3547 := by norm_num
private theorem w373BasePrime25411 : Nat.Prime 25411 := by norm_num
private theorem w373BasePrime3244781413 : Nat.Prime 3244781413 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(3547,1),(25411,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w373BasePrime2 | exact w373BasePrime3 | exact w373BasePrime3547 | exact w373BasePrime25411
  · decide +kernel
private theorem w373BasePrime11603338332889 : Nat.Prime 11603338332889 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,3),(3,1),(149,1),(3244781413,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w373BasePrime2 | exact w373BasePrime3 | exact w373BasePrime149 | exact w373BasePrime3244781413
  · decide +kernel
theorem w373PrimeP : w373P.Prime := w373BasePrime11603338332889
theorem w373PrimeQ : w373Q.Prime :=
  prime_power_pocklington_fast w373P 254 w373Q 2 w373PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w373Window : intervalExcluded (w373N+1) w373U :=
  prime_power_adjacent_window w373P 253 w373Q w373N w373U 27 2
    w373PrimeP w373PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w373Complete : intervalExcluded 2 w373U :=
  intervalExcluded_join _ _ _ _ w372Complete w373Window (by decide +kernel)
theorem gap_at_least_three_w373 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w373U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w373Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w373PrimeQ
#print axioms w373Window
#print axioms gap_at_least_three_w373
end Erdos287
