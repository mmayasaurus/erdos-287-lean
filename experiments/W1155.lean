module
public import W1154
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1155P : Nat := 1641430513
def w1155H : Nat := w1155P^376
def w1155N : Nat := 2*w1155H
def w1155Q : Nat := w1155N-1
def w1155U : Nat := 13590*(w1155Q/5000)
private theorem w1155BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1155BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1155BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1155BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1155BasePrime29153 : Nat.Prime 29153 := by norm_num
private theorem w1155BasePrime1641430513 : Nat.Prime 1641430513 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,2),(17,1),(23,1),(29153,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1155BasePrime2 | exact w1155BasePrime3 | exact w1155BasePrime17 | exact w1155BasePrime23 | exact w1155BasePrime29153
  · decide +kernel
theorem w1155PrimeP : w1155P.Prime := w1155BasePrime1641430513
theorem w1155PrimeQ : w1155Q.Prime :=
  companion_pair_pocklington w1155P 376 w1155Q w1155N 5 11513 w1155PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1155Window : intervalExcluded (w1155Q+1) w1155U :=
  prime_power_adjacent_window_both w1155Q 0 w1155P 375 w1155Q w1155U 2 5
    w1155PrimeQ w1155PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1155Complete : intervalExcluded 2 w1155U :=
  intervalExcluded_join _ _ _ _ w1154Complete w1155Window (by decide +kernel)
theorem gap_at_least_three_w1155 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1155U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1155Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1155PrimeQ
#print axioms w1155Window
#print axioms gap_at_least_three_w1155
end Erdos287
