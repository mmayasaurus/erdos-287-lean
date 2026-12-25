module
public import W492
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w493P : Nat := 1324689893
def w493H : Nat := w493P^366
def w493N : Nat := 6*w493H
def w493Q : Nat := w493N-1
def w493U : Nat := 13590*(w493Q/5000)
private theorem w493BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w493BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w493BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w493BasePrime181 : Nat.Prime 181 := by norm_num
private theorem w493BasePrime1093 : Nat.Prime 1093 := by norm_num
private theorem w493BasePrime10682983 : Nat.Prime 10682983 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(181,1),(1093,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w493BasePrime2 | exact w493BasePrime3 | exact w493BasePrime181 | exact w493BasePrime1093
  · decide +kernel
private theorem w493BasePrime1324689893 : Nat.Prime 1324689893 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(31,1),(10682983,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w493BasePrime2 | exact w493BasePrime31 | exact w493BasePrime10682983
  · decide +kernel
theorem w493PrimeP : w493P.Prime := w493BasePrime1324689893
theorem w493PrimeQ : w493Q.Prime :=
  companion_pair_pocklington w493P 366 w493Q w493N 3 11095 w493PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w493Window : intervalExcluded (w493Q+1) w493U :=
  prime_power_adjacent_window_both w493Q 0 w493P 365 w493Q w493U 2 16
    w493PrimeQ w493PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w493Complete : intervalExcluded 2 w493U :=
  intervalExcluded_join _ _ _ _ w492Complete w493Window (by decide +kernel)
theorem gap_at_least_three_w493 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w493U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w493Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w493PrimeQ
#print axioms w493Window
#print axioms gap_at_least_three_w493
end Erdos287
