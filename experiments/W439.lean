module
public import W438
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w439P : Nat := 2685673
def w439H : Nat := w439P^518
def w439N : Nat := 2*w439H
def w439Q : Nat := w439N-1
def w439U : Nat := 13590*(w439Q/5000)
private theorem w439BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w439BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w439BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w439BasePrime3391 : Nat.Prime 3391 := by norm_num
private theorem w439BasePrime2685673 : Nat.Prime 2685673 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(11,1),(3391,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w439BasePrime2 | exact w439BasePrime3 | exact w439BasePrime11 | exact w439BasePrime3391
  · decide +kernel
theorem w439PrimeP : w439P.Prime := w439BasePrime2685673
theorem w439PrimeQ : w439Q.Prime :=
  companion_pair_pocklington w439P 518 w439Q w439N 3 11065 w439PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w439Window : intervalExcluded (w439Q+1) w439U :=
  prime_power_adjacent_window_both w439Q 0 w439P 517 w439Q w439U 2 5
    w439PrimeQ w439PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w439Complete : intervalExcluded 2 w439U :=
  intervalExcluded_join _ _ _ _ w438Complete w439Window (by decide +kernel)
theorem gap_at_least_three_w439 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w439U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w439Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w439PrimeQ
#print axioms w439Window
#print axioms gap_at_least_three_w439
end Erdos287
