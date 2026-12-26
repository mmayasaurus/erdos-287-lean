module
public import W807
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w808P : Nat := 6035327
def w808H : Nat := w808P^501
def w808N : Nat := 4*w808H
def w808Q : Nat := w808N-1
def w808U : Nat := 13590*(w808Q/5000)
private theorem w808BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w808BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w808BasePrime274333 : Nat.Prime 274333 := by norm_num
private theorem w808BasePrime6035327 : Nat.Prime 6035327 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11,1),(274333,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w808BasePrime2 | exact w808BasePrime11 | exact w808BasePrime274333
  · decide +kernel
theorem w808PrimeP : w808P.Prime := w808BasePrime6035327
theorem w808PrimeQ : w808Q.Prime :=
  companion_pair_pocklington w808P 501 w808Q w808N 3 11289 w808PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w808Window : intervalExcluded (w808Q+1) w808U :=
  prime_power_adjacent_window_both w808Q 0 w808P 500 w808Q w808U 2 10
    w808PrimeQ w808PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w808Complete : intervalExcluded 2 w808U :=
  intervalExcluded_join _ _ _ _ w807Complete w808Window (by decide +kernel)
theorem gap_at_least_three_w808 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w808U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w808Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w808PrimeQ
#print axioms w808Window
#print axioms gap_at_least_three_w808
end Erdos287
