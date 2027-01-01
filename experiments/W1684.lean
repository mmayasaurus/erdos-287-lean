module
public import W1683
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1684P : Nat := 281088813601
def w1684H : Nat := w1684P^311
def w1684N : Nat := 2*w1684H
def w1684Q : Nat := w1684N-1
def w1684U : Nat := 13590*(w1684Q/5000)
private theorem w1684BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1684BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1684BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1684BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1684BasePrime265579 : Nat.Prime 265579 := by norm_num
private theorem w1684BasePrime281088813601 : Nat.Prime 281088813601 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=26) (factorization:=[(2,5),(3,3),(5,2),(7,2),(265579,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1684BasePrime2 | exact w1684BasePrime3 | exact w1684BasePrime5 | exact w1684BasePrime7 | exact w1684BasePrime265579
  · decide +kernel
theorem w1684PrimeP : w1684P.Prime := w1684BasePrime281088813601
theorem w1684PrimeQ : w1684Q.Prime :=
  companion_pair_pocklington w1684P 311 w1684Q w1684N 11 11831 w1684PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1684Window : intervalExcluded (w1684Q+1) w1684U :=
  prime_power_adjacent_window_both w1684Q 0 w1684P 310 w1684Q w1684U 2 5
    w1684PrimeQ w1684PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1684Complete : intervalExcluded 2 w1684U :=
  intervalExcluded_join _ _ _ _ w1683Complete w1684Window (by decide +kernel)
theorem gap_at_least_three_w1684 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1684U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1684Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1684PrimeQ
#print axioms w1684Window
#print axioms gap_at_least_three_w1684
end Erdos287
