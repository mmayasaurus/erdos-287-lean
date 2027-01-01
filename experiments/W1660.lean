module
public import W1659
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1660P : Nat := 44325328609
def w1660H : Nat := w1660P^334
def w1660N : Nat := 2*w1660H
def w1660Q : Nat := w1660N-1
def w1660U : Nat := 13590*(w1660Q/5000)
private theorem w1660BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1660BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1660BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1660BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1660BasePrime736399 : Nat.Prime 736399 := by norm_num
private theorem w1660BasePrime44325328609 : Nat.Prime 44325328609 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=31) (factorization:=[(2,5),(3,2),(11,1),(19,1),(736399,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1660BasePrime2 | exact w1660BasePrime3 | exact w1660BasePrime11 | exact w1660BasePrime19 | exact w1660BasePrime736399
  · decide +kernel
theorem w1660PrimeP : w1660P.Prime := w1660BasePrime44325328609
theorem w1660PrimeQ : w1660Q.Prime :=
  companion_pair_pocklington w1660P 334 w1660Q w1660N 5 11815 w1660PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1660Window : intervalExcluded (w1660Q+1) w1660U :=
  prime_power_adjacent_window_both w1660Q 0 w1660P 333 w1660Q w1660U 2 5
    w1660PrimeQ w1660PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1660Complete : intervalExcluded 2 w1660U :=
  intervalExcluded_join _ _ _ _ w1659Complete w1660Window (by decide +kernel)
theorem gap_at_least_three_w1660 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1660U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1660Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1660PrimeQ
#print axioms w1660Window
#print axioms gap_at_least_three_w1660
end Erdos287
