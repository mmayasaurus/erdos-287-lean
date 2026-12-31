module
public import W1428
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1429P : Nat := 47826250099
def w1429H : Nat := w1429P^329
def w1429N : Nat := 2*w1429H
def w1429Q : Nat := w1429N-1
def w1429U : Nat := 13590*(w1429Q/5000)
private theorem w1429BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1429BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1429BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1429BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1429BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1429BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w1429BasePrime1103 : Nat.Prime 1103 := by norm_num
private theorem w1429BasePrime19584869 : Nat.Prime 19584869 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(23,1),(193,1),(1103,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1429BasePrime2 | exact w1429BasePrime23 | exact w1429BasePrime193 | exact w1429BasePrime1103
  · decide +kernel
private theorem w1429BasePrime47826250099 : Nat.Prime 47826250099 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(11,1),(37,1),(19584869,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1429BasePrime2 | exact w1429BasePrime3 | exact w1429BasePrime11 | exact w1429BasePrime37 | exact w1429BasePrime19584869
  · decide +kernel
theorem w1429PrimeP : w1429P.Prime := w1429BasePrime47826250099
theorem w1429PrimeQ : w1429Q.Prime :=
  companion_pair_pocklington w1429P 329 w1429Q w1429N 3 11674 w1429PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1429Window : intervalExcluded (w1429Q+1) w1429U :=
  prime_power_adjacent_window_both w1429Q 0 w1429P 328 w1429Q w1429U 2 5
    w1429PrimeQ w1429PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1429Complete : intervalExcluded 2 w1429U :=
  intervalExcluded_join _ _ _ _ w1428Complete w1429Window (by decide +kernel)
theorem gap_at_least_three_w1429 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1429U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1429Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1429PrimeQ
#print axioms w1429Window
#print axioms gap_at_least_three_w1429
end Erdos287
