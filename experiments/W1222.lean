module
public import W1221
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1222P : Nat := 8449729
def w1222H : Nat := w1222P^502
def w1222N : Nat := 2*w1222H
def w1222Q : Nat := w1222N-1
def w1222U : Nat := 13590*(w1222Q/5000)
private theorem w1222BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1222BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1222BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1222BasePrime6287 : Nat.Prime 6287 := by norm_num
private theorem w1222BasePrime8449729 : Nat.Prime 8449729 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,6),(3,1),(7,1),(6287,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1222BasePrime2 | exact w1222BasePrime3 | exact w1222BasePrime7 | exact w1222BasePrime6287
  · decide +kernel
theorem w1222PrimeP : w1222P.Prime := w1222BasePrime8449729
theorem w1222PrimeQ : w1222Q.Prime :=
  companion_pair_pocklington w1222P 502 w1222Q w1222N 9 11554 w1222PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1222Window : intervalExcluded (w1222Q+1) w1222U :=
  prime_power_adjacent_window_both w1222Q 0 w1222P 501 w1222Q w1222U 2 5
    w1222PrimeQ w1222PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1222Complete : intervalExcluded 2 w1222U :=
  intervalExcluded_join _ _ _ _ w1221Complete w1222Window (by decide +kernel)
theorem gap_at_least_three_w1222 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1222U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1222Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1222PrimeQ
#print axioms w1222Window
#print axioms gap_at_least_three_w1222
end Erdos287
