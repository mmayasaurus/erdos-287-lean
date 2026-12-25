module
public import W420
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w421P : Nat := 1465160659
def w421H : Nat := w421P^363
def w421N : Nat := 6*w421H
def w421Q : Nat := w421N-1
def w421U : Nat := 13590*(w421Q/5000)
private theorem w421BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w421BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w421BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w421BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w421BasePrime97327 : Nat.Prime 97327 := by norm_num
private theorem w421BasePrime1465160659 : Nat.Prime 1465160659 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(13,1),(193,1),(97327,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w421BasePrime2 | exact w421BasePrime3 | exact w421BasePrime13 | exact w421BasePrime193 | exact w421BasePrime97327
  · decide +kernel
theorem w421PrimeP : w421P.Prime := w421BasePrime1465160659
theorem w421PrimeQ : w421Q.Prime :=
  companion_pair_pocklington w421P 363 w421Q w421N 3 11057 w421PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w421Window : intervalExcluded (w421Q+1) w421U :=
  prime_power_adjacent_window_both w421Q 0 w421P 362 w421Q w421U 2 16
    w421PrimeQ w421PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w421Complete : intervalExcluded 2 w421U :=
  intervalExcluded_join _ _ _ _ w420Complete w421Window (by decide +kernel)
theorem gap_at_least_three_w421 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w421U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w421Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w421PrimeQ
#print axioms w421Window
#print axioms gap_at_least_three_w421
end Erdos287
