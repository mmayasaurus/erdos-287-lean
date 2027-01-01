module
public import W1560
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1561P : Nat := 947777531
def w1561H : Nat := w1561P^394
def w1561N : Nat := 2*w1561H
def w1561Q : Nat := w1561N-1
def w1561U : Nat := 13590*(w1561Q/5000)
private theorem w1561BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1561BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1561BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1561BasePrime1153 : Nat.Prime 1153 := by norm_num
private theorem w1561BasePrime11743 : Nat.Prime 11743 := by norm_num
private theorem w1561BasePrime947777531 : Nat.Prime 947777531 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(7,1),(1153,1),(11743,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1561BasePrime2 | exact w1561BasePrime5 | exact w1561BasePrime7 | exact w1561BasePrime1153 | exact w1561BasePrime11743
  · decide +kernel
theorem w1561PrimeP : w1561P.Prime := w1561BasePrime947777531
theorem w1561PrimeQ : w1561Q.Prime :=
  companion_pair_pocklington w1561P 394 w1561Q w1561N 9 11752 w1561PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1561Window : intervalExcluded (w1561Q+1) w1561U :=
  prime_power_adjacent_window_both w1561Q 0 w1561P 393 w1561Q w1561U 2 5
    w1561PrimeQ w1561PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1561Complete : intervalExcluded 2 w1561U :=
  intervalExcluded_join _ _ _ _ w1560Complete w1561Window (by decide +kernel)
theorem gap_at_least_three_w1561 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1561U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1561Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1561PrimeQ
#print axioms w1561Window
#print axioms gap_at_least_three_w1561
end Erdos287
