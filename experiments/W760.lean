module
public import W759
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w760P : Nat := 9221768681
def w760H : Nat := w760P^340
def w760N : Nat := 2*w760H
def w760Q : Nat := w760N-1
def w760U : Nat := 13590*(w760Q/5000)
private theorem w760BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w760BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w760BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w760BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w760BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w760BasePrime647 : Nat.Prime 647 := by norm_num
private theorem w760BasePrime230544217 : Nat.Prime 230544217 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,3),(3,2),(7,2),(101,1),(647,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w760BasePrime2 | exact w760BasePrime3 | exact w760BasePrime7 | exact w760BasePrime101 | exact w760BasePrime647
  · decide +kernel
private theorem w760BasePrime9221768681 : Nat.Prime 9221768681 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(230544217,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w760BasePrime2 | exact w760BasePrime5 | exact w760BasePrime230544217
  · decide +kernel
theorem w760PrimeP : w760P.Prime := w760BasePrime9221768681
theorem w760PrimeQ : w760Q.Prime :=
  companion_pair_pocklington w760P 340 w760Q w760N 17 11257 w760PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w760Window : intervalExcluded (w760Q+1) w760U :=
  prime_power_adjacent_window_both w760Q 0 w760P 339 w760Q w760U 2 5
    w760PrimeQ w760PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w760Complete : intervalExcluded 2 w760U :=
  intervalExcluded_join _ _ _ _ w759Complete w760Window (by decide +kernel)
theorem gap_at_least_three_w760 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w760U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w760Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w760PrimeQ
#print axioms w760Window
#print axioms gap_at_least_three_w760
end Erdos287
