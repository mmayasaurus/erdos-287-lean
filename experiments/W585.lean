module
public import W584
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w585P : Nat := 1956720916481
def w585H : Nat := w585P^273
def w585N : Nat := 4*w585H
def w585Q : Nat := w585N-1
def w585U : Nat := 13590*(w585Q/5000)
private theorem w585BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w585BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w585BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w585BasePrime409 : Nat.Prime 409 := by norm_num
private theorem w585BasePrime42473 : Nat.Prime 42473 := by norm_num
private theorem w585BasePrime1956720916481 : Nat.Prime 1956720916481 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,11),(5,1),(11,1),(409,1),(42473,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w585BasePrime2 | exact w585BasePrime5 | exact w585BasePrime11 | exact w585BasePrime409 | exact w585BasePrime42473
  · decide +kernel
theorem w585PrimeP : w585P.Prime := w585BasePrime1956720916481
theorem w585PrimeQ : w585Q.Prime :=
  companion_pair_pocklington w585P 273 w585Q w585N 3 11151 w585PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w585Window : intervalExcluded (w585Q+1) w585U :=
  prime_power_adjacent_window_both w585Q 0 w585P 272 w585Q w585U 2 10
    w585PrimeQ w585PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w585Complete : intervalExcluded 2 w585U :=
  intervalExcluded_join _ _ _ _ w584Complete w585Window (by decide +kernel)
theorem gap_at_least_three_w585 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w585U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w585Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w585PrimeQ
#print axioms w585Window
#print axioms gap_at_least_three_w585
end Erdos287
