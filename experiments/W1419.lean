module
public import W1418
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1419P : Nat := 1727250337819
def w1419H : Nat := w1419P^287
def w1419N : Nat := 8*w1419H
def w1419Q : Nat := w1419N-1
def w1419U : Nat := 13590*(w1419Q/5000)
private theorem w1419BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1419BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1419BasePrime3331 : Nat.Prime 3331 := by norm_num
private theorem w1419BasePrime800213 : Nat.Prime 800213 := by norm_num
private theorem w1419BasePrime9602557 : Nat.Prime 9602557 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(800213,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1419BasePrime2 | exact w1419BasePrime3 | exact w1419BasePrime800213
  · decide +kernel
private theorem w1419BasePrime1727250337819 : Nat.Prime 1727250337819 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(3331,1),(9602557,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1419BasePrime2 | exact w1419BasePrime3 | exact w1419BasePrime3331 | exact w1419BasePrime9602557
  · decide +kernel
theorem w1419PrimeP : w1419P.Prime := w1419BasePrime1727250337819
theorem w1419PrimeQ : w1419Q.Prime :=
  companion_pair_pocklington w1419P 287 w1419Q w1419N 4 11672 w1419PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1419Window : intervalExcluded (w1419Q+1) w1419U :=
  prime_power_adjacent_window_both w1419Q 0 w1419P 286 w1419Q w1419U 2 21
    w1419PrimeQ w1419PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1419Complete : intervalExcluded 2 w1419U :=
  intervalExcluded_join _ _ _ _ w1418Complete w1419Window (by decide +kernel)
theorem gap_at_least_three_w1419 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1419U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1419Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1419PrimeQ
#print axioms w1419Window
#print axioms gap_at_least_three_w1419
end Erdos287
