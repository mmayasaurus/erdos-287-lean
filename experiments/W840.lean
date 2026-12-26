module
public import W839
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w840P : Nat := 36539561
def w840H : Nat := w840P^450
def w840N : Nat := 2*w840H
def w840Q : Nat := w840N-1
def w840U : Nat := 13590*(w840Q/5000)
private theorem w840BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w840BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w840BasePrime197 : Nat.Prime 197 := by norm_num
private theorem w840BasePrime4637 : Nat.Prime 4637 := by norm_num
private theorem w840BasePrime36539561 : Nat.Prime 36539561 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,3),(5,1),(197,1),(4637,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w840BasePrime2 | exact w840BasePrime5 | exact w840BasePrime197 | exact w840BasePrime4637
  · decide +kernel
theorem w840PrimeP : w840P.Prime := w840BasePrime36539561
theorem w840PrimeQ : w840Q.Prime :=
  companion_pair_pocklington w840P 450 w840Q w840N 27 11308 w840PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w840Window : intervalExcluded (w840Q+1) w840U :=
  prime_power_adjacent_window_both w840Q 0 w840P 449 w840Q w840U 2 5
    w840PrimeQ w840PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w840Complete : intervalExcluded 2 w840U :=
  intervalExcluded_join _ _ _ _ w839Complete w840Window (by decide +kernel)
theorem gap_at_least_three_w840 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w840U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w840Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w840PrimeQ
#print axioms w840Window
#print axioms gap_at_least_three_w840
end Erdos287
