module
public import W1704
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1705P : Nat := 631242151
def w1705H : Nat := w1705P^405
def w1705N : Nat := 2*w1705H
def w1705Q : Nat := w1705N-1
def w1705U : Nat := 13590*(w1705Q/5000)
private theorem w1705BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1705BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1705BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1705BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1705BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1705BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1705BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1705BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1705BasePrime631242151 : Nat.Prime 631242151 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(5,2),(7,1),(11,1),(31,1),(41,1),(43,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1705BasePrime2 | exact w1705BasePrime3 | exact w1705BasePrime5 | exact w1705BasePrime7 | exact w1705BasePrime11 | exact w1705BasePrime31 | exact w1705BasePrime41 | exact w1705BasePrime43
  · decide +kernel
theorem w1705PrimeP : w1705P.Prime := w1705BasePrime631242151
theorem w1705PrimeQ : w1705Q.Prime :=
  companion_pair_pocklington w1705P 405 w1705Q w1705N 6 11842 w1705PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1705Window : intervalExcluded (w1705Q+1) w1705U :=
  prime_power_adjacent_window_both w1705Q 0 w1705P 404 w1705Q w1705U 2 5
    w1705PrimeQ w1705PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1705Complete : intervalExcluded 2 w1705U :=
  intervalExcluded_join _ _ _ _ w1704Complete w1705Window (by decide +kernel)
theorem gap_at_least_three_w1705 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1705U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1705Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1705PrimeQ
#print axioms w1705Window
#print axioms gap_at_least_three_w1705
end Erdos287
