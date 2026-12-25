module
public import W525
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w526P : Nat := 654702229717
def w526H : Nat := w526P^283
def w526N : Nat := 8*w526H
def w526Q : Nat := w526N-1
def w526U : Nat := 13590*(w526Q/5000)
private theorem w526BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w526BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w526BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w526BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w526BasePrime311 : Nat.Prime 311 := by norm_num
private theorem w526BasePrime4297 : Nat.Prime 4297 := by norm_num
private theorem w526BasePrime54558519143 : Nat.Prime 54558519143 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(137,1),(149,1),(311,1),(4297,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w526BasePrime2 | exact w526BasePrime137 | exact w526BasePrime149 | exact w526BasePrime311 | exact w526BasePrime4297
  · decide +kernel
private theorem w526BasePrime654702229717 : Nat.Prime 654702229717 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(54558519143,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w526BasePrime2 | exact w526BasePrime3 | exact w526BasePrime54558519143
  · decide +kernel
theorem w526PrimeP : w526P.Prime := w526BasePrime654702229717
theorem w526PrimeQ : w526Q.Prime :=
  companion_pair_pocklington w526P 283 w526Q w526N 3 11113 w526PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w526Window : intervalExcluded (w526Q+1) w526U :=
  prime_power_adjacent_window_both w526Q 0 w526P 282 w526Q w526U 2 21
    w526PrimeQ w526PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w526Complete : intervalExcluded 2 w526U :=
  intervalExcluded_join _ _ _ _ w525Complete w526Window (by decide +kernel)
theorem gap_at_least_three_w526 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w526U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w526Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w526PrimeQ
#print axioms w526Window
#print axioms gap_at_least_three_w526
end Erdos287
