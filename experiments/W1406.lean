module
public import W1405
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1406P : Nat := 2612507
def w1406H : Nat := w1406P^547
def w1406N : Nat := 6*w1406H
def w1406Q : Nat := w1406N-1
def w1406U : Nat := 13590*(w1406Q/5000)
private theorem w1406BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1406BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1406BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w1406BasePrime1129 : Nat.Prime 1129 := by norm_num
private theorem w1406BasePrime2612507 : Nat.Prime 2612507 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,1),(89,1),(1129,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1406BasePrime2 | exact w1406BasePrime13 | exact w1406BasePrime89 | exact w1406BasePrime1129
  · decide +kernel
theorem w1406PrimeP : w1406P.Prime := w1406BasePrime2612507
theorem w1406PrimeQ : w1406Q.Prime :=
  companion_pair_pocklington w1406P 547 w1406Q w1406N 3 11664 w1406PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1406Window : intervalExcluded (w1406Q+1) w1406U :=
  prime_power_adjacent_window_both w1406Q 0 w1406P 546 w1406Q w1406U 2 16
    w1406PrimeQ w1406PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1406Complete : intervalExcluded 2 w1406U :=
  intervalExcluded_join _ _ _ _ w1405Complete w1406Window (by decide +kernel)
theorem gap_at_least_three_w1406 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1406U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1406Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1406PrimeQ
#print axioms w1406Window
#print axioms gap_at_least_three_w1406
end Erdos287
