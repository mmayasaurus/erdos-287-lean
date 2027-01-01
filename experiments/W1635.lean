module
public import W1634
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1635P : Nat := 29904169
def w1635H : Nat := w1635P^475
def w1635N : Nat := 2*w1635H
def w1635Q : Nat := w1635N-1
def w1635U : Nat := 13590*(w1635Q/5000)
private theorem w1635BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1635BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1635BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1635BasePrime178001 : Nat.Prime 178001 := by norm_num
private theorem w1635BasePrime29904169 : Nat.Prime 29904169 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=53) (factorization:=[(2,3),(3,1),(7,1),(178001,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1635BasePrime2 | exact w1635BasePrime3 | exact w1635BasePrime7 | exact w1635BasePrime178001
  · decide +kernel
theorem w1635PrimeP : w1635P.Prime := w1635BasePrime29904169
theorem w1635PrimeQ : w1635Q.Prime :=
  companion_pair_pocklington w1635P 475 w1635Q w1635N 3 11799 w1635PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1635Window : intervalExcluded (w1635Q+1) w1635U :=
  prime_power_adjacent_window_both w1635Q 0 w1635P 474 w1635Q w1635U 2 5
    w1635PrimeQ w1635PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1635Complete : intervalExcluded 2 w1635U :=
  intervalExcluded_join _ _ _ _ w1634Complete w1635Window (by decide +kernel)
theorem gap_at_least_three_w1635 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1635U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1635Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1635PrimeQ
#print axioms w1635Window
#print axioms gap_at_least_three_w1635
end Erdos287
