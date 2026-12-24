module
public import W334
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w335P : Nat := 1651268246051
def w335H : Nat := w335P^271
def w335N : Nat := 10*w335H
def w335Q : Nat := w335N-1
def w335U : Nat := 13590*(w335Q/5000)
private theorem w335BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w335BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w335BasePrime617 : Nat.Prime 617 := by norm_num
private theorem w335BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w335BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w335BasePrime25933 : Nat.Prime 25933 := by norm_num
private theorem w335BasePrime53525713 : Nat.Prime 53525713 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,1),(43,1),(25933,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w335BasePrime2 | exact w335BasePrime3 | exact w335BasePrime43 | exact w335BasePrime25933
  · decide +kernel
private theorem w335BasePrime1651268246051 : Nat.Prime 1651268246051 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,2),(617,1),(53525713,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w335BasePrime2 | exact w335BasePrime5 | exact w335BasePrime617 | exact w335BasePrime53525713
  · decide +kernel
theorem w335PrimeP : w335P.Prime := w335BasePrime1651268246051
theorem w335PrimeQ : w335Q.Prime :=
  companion_pair_pocklington w335P 271 w335Q w335N 6 11004 w335PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w335Window : intervalExcluded (w335Q+1) w335U :=
  prime_power_adjacent_window_both w335Q 0 w335P 270 w335Q w335U 2 27
    w335PrimeQ w335PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w335Complete : intervalExcluded 2 w335U :=
  intervalExcluded_join _ _ _ _ w334Complete w335Window (by decide +kernel)
theorem gap_at_least_three_w335 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w335U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w335Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w335PrimeQ
#print axioms w335Window
#print axioms gap_at_least_three_w335
end Erdos287
