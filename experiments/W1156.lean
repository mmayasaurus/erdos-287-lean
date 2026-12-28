module
public import W1155
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1156P : Nat := 6950275687
def w1156H : Nat := w1156P^352
def w1156N : Nat := 8*w1156H
def w1156Q : Nat := w1156N-1
def w1156U : Nat := 13590*(w1156Q/5000)
private theorem w1156BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1156BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1156BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1156BasePrime353 : Nat.Prime 353 := by norm_num
private theorem w1156BasePrime907 : Nat.Prime 907 := by norm_num
private theorem w1156BasePrime1921027 : Nat.Prime 1921027 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(353,1),(907,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1156BasePrime2 | exact w1156BasePrime3 | exact w1156BasePrime353 | exact w1156BasePrime907
  · decide +kernel
private theorem w1156BasePrime6950275687 : Nat.Prime 6950275687 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(67,1),(1921027,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1156BasePrime2 | exact w1156BasePrime3 | exact w1156BasePrime67 | exact w1156BasePrime1921027
  · decide +kernel
theorem w1156PrimeP : w1156P.Prime := w1156BasePrime6950275687
theorem w1156PrimeQ : w1156Q.Prime :=
  companion_pair_pocklington w1156P 352 w1156Q w1156N 3 11513 w1156PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1156Window : intervalExcluded (w1156Q+1) w1156U :=
  prime_power_adjacent_window_both w1156Q 0 w1156P 351 w1156Q w1156U 2 21
    w1156PrimeQ w1156PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1156Complete : intervalExcluded 2 w1156U :=
  intervalExcluded_join _ _ _ _ w1155Complete w1156Window (by decide +kernel)
theorem gap_at_least_three_w1156 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1156U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1156Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1156PrimeQ
#print axioms w1156Window
#print axioms gap_at_least_three_w1156
end Erdos287
