module
public import W948
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w949P : Nat := 29808576181
def w949H : Nat := w949P^327
def w949N : Nat := 2*w949H
def w949Q : Nat := w949N-1
def w949U : Nat := 13590*(w949Q/5000)
private theorem w949BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w949BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w949BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w949BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w949BasePrime756179 : Nat.Prime 756179 := by norm_num
private theorem w949BasePrime29808576181 : Nat.Prime 29808576181 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(5,1),(73,1),(756179,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w949BasePrime2 | exact w949BasePrime3 | exact w949BasePrime5 | exact w949BasePrime73 | exact w949BasePrime756179
  · decide +kernel
theorem w949PrimeP : w949P.Prime := w949BasePrime29808576181
theorem w949PrimeQ : w949Q.Prime :=
  companion_pair_pocklington w949P 327 w949Q w949N 9 11380 w949PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w949Window : intervalExcluded (w949Q+1) w949U :=
  prime_power_adjacent_window_both w949Q 0 w949P 326 w949Q w949U 2 5
    w949PrimeQ w949PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w949Complete : intervalExcluded 2 w949U :=
  intervalExcluded_join _ _ _ _ w948Complete w949Window (by decide +kernel)
theorem gap_at_least_three_w949 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w949U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w949Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w949PrimeQ
#print axioms w949Window
#print axioms gap_at_least_three_w949
end Erdos287
