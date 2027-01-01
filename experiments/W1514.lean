module
public import W1513
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1514P : Nat := 1043535637
def w1514H : Nat := w1514P^391
def w1514N : Nat := 6*w1514H
def w1514Q : Nat := w1514N-1
def w1514U : Nat := 13590*(w1514Q/5000)
private theorem w1514BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1514BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1514BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1514BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1514BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w1514BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w1514BasePrime1043535637 : Nat.Prime 1043535637 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,4),(11,1),(13,1),(101,1),(223,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1514BasePrime2 | exact w1514BasePrime3 | exact w1514BasePrime11 | exact w1514BasePrime13 | exact w1514BasePrime101 | exact w1514BasePrime223
  · decide +kernel
theorem w1514PrimeP : w1514P.Prime := w1514BasePrime1043535637
theorem w1514PrimeQ : w1514Q.Prime :=
  companion_pair_pocklington w1514P 391 w1514Q w1514N 3 11718 w1514PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1514Window : intervalExcluded (w1514Q+1) w1514U :=
  prime_power_adjacent_window_both w1514Q 0 w1514P 390 w1514Q w1514U 2 16
    w1514PrimeQ w1514PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1514Complete : intervalExcluded 2 w1514U :=
  intervalExcluded_join _ _ _ _ w1513Complete w1514Window (by decide +kernel)
theorem gap_at_least_three_w1514 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1514U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1514Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1514PrimeQ
#print axioms w1514Window
#print axioms gap_at_least_three_w1514
end Erdos287
