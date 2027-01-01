module
public import W1761
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1762P : Nat := 1187850907
def w1762H : Nat := w1762P^394
def w1762N : Nat := 2*w1762H
def w1762Q : Nat := w1762N-1
def w1762U : Nat := 13590*(w1762Q/5000)
private theorem w1762BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1762BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1762BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1762BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1762BasePrime9949 : Nat.Prime 9949 := by norm_num
private theorem w1762BasePrime1187850907 : Nat.Prime 1187850907 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=12) (factorization:=[(2,1),(3,4),(11,1),(67,1),(9949,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1762BasePrime2 | exact w1762BasePrime3 | exact w1762BasePrime11 | exact w1762BasePrime67 | exact w1762BasePrime9949
  · decide +kernel
theorem w1762PrimeP : w1762P.Prime := w1762BasePrime1187850907
theorem w1762PrimeQ : w1762Q.Prime :=
  companion_pair_pocklington w1762P 394 w1762Q w1762N 3 11880 w1762PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1762Window : intervalExcluded (w1762Q+1) w1762U :=
  prime_power_adjacent_window_both w1762Q 0 w1762P 393 w1762Q w1762U 2 5
    w1762PrimeQ w1762PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1762Complete : intervalExcluded 2 w1762U :=
  intervalExcluded_join _ _ _ _ w1761Complete w1762Window (by decide +kernel)
theorem gap_at_least_three_w1762 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1762U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1762Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1762PrimeQ
#print axioms w1762Window
#print axioms gap_at_least_three_w1762
end Erdos287
