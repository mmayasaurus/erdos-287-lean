module
public import W560
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w561P : Nat := 1143480721
def w561H : Nat := w561P^370
def w561N : Nat := 8*w561H
def w561Q : Nat := w561N-1
def w561U : Nat := 13590*(w561Q/5000)
private theorem w561BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w561BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w561BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w561BasePrime139 : Nat.Prime 139 := by norm_num
private theorem w561BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w561BasePrime227 : Nat.Prime 227 := by norm_num
private theorem w561BasePrime1143480721 : Nat.Prime 1143480721 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,4),(3,1),(5,1),(139,1),(151,1),(227,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w561BasePrime2 | exact w561BasePrime3 | exact w561BasePrime5 | exact w561BasePrime139 | exact w561BasePrime151 | exact w561BasePrime227
  · decide +kernel
theorem w561PrimeP : w561P.Prime := w561BasePrime1143480721
theorem w561PrimeQ : w561Q.Prime :=
  companion_pair_pocklington w561P 370 w561Q w561N 3 11138 w561PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w561Window : intervalExcluded (w561Q+1) w561U :=
  prime_power_adjacent_window_both w561Q 0 w561P 369 w561Q w561U 2 21
    w561PrimeQ w561PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w561Complete : intervalExcluded 2 w561U :=
  intervalExcluded_join _ _ _ _ w560Complete w561Window (by decide +kernel)
theorem gap_at_least_three_w561 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w561U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w561Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w561PrimeQ
#print axioms w561Window
#print axioms gap_at_least_three_w561
end Erdos287
