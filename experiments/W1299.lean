module
public import W1298
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1299P : Nat := 31898281
def w1299H : Nat := w1299P^465
def w1299N : Nat := 2*w1299H
def w1299Q : Nat := w1299N-1
def w1299U : Nat := 13590*(w1299Q/5000)
private theorem w1299BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1299BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1299BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1299BasePrime265819 : Nat.Prime 265819 := by norm_num
private theorem w1299BasePrime31898281 : Nat.Prime 31898281 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=41) (factorization:=[(2,3),(3,1),(5,1),(265819,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1299BasePrime2 | exact w1299BasePrime3 | exact w1299BasePrime5 | exact w1299BasePrime265819
  · decide +kernel
theorem w1299PrimeP : w1299P.Prime := w1299BasePrime31898281
theorem w1299PrimeQ : w1299Q.Prime :=
  companion_pair_pocklington w1299P 465 w1299Q w1299N 9 11594 w1299PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1299Window : intervalExcluded (w1299Q+1) w1299U :=
  prime_power_adjacent_window_both w1299Q 0 w1299P 464 w1299Q w1299U 2 5
    w1299PrimeQ w1299PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1299Complete : intervalExcluded 2 w1299U :=
  intervalExcluded_join _ _ _ _ w1298Complete w1299Window (by decide +kernel)
theorem gap_at_least_three_w1299 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1299U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1299Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1299PrimeQ
#print axioms w1299Window
#print axioms gap_at_least_three_w1299
end Erdos287
