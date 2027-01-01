module
public import W1743
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1744P : Nat := 58373891
def w1744H : Nat := w1744P^460
def w1744N : Nat := 2*w1744H
def w1744Q : Nat := w1744N-1
def w1744U : Nat := 13590*(w1744Q/5000)
private theorem w1744BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1744BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1744BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1744BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1744BasePrime3889 : Nat.Prime 3889 := by norm_num
private theorem w1744BasePrime58373891 : Nat.Prime 58373891 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(19,1),(79,1),(3889,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1744BasePrime2 | exact w1744BasePrime5 | exact w1744BasePrime19 | exact w1744BasePrime79 | exact w1744BasePrime3889
  · decide +kernel
theorem w1744PrimeP : w1744P.Prime := w1744BasePrime58373891
theorem w1744PrimeQ : w1744Q.Prime :=
  companion_pair_pocklington w1744P 460 w1744Q w1744N 5 11870 w1744PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1744Window : intervalExcluded (w1744Q+1) w1744U :=
  prime_power_adjacent_window_both w1744Q 0 w1744P 459 w1744Q w1744U 2 5
    w1744PrimeQ w1744PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1744Complete : intervalExcluded 2 w1744U :=
  intervalExcluded_join _ _ _ _ w1743Complete w1744Window (by decide +kernel)
theorem gap_at_least_three_w1744 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1744U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1744Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1744PrimeQ
#print axioms w1744Window
#print axioms gap_at_least_three_w1744
end Erdos287
