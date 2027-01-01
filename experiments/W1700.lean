module
public import W1699
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1700P : Nat := 1527199577
def w1700H : Nat := w1700P^388
def w1700N : Nat := 2*w1700H
def w1700Q : Nat := w1700N-1
def w1700U : Nat := 13590*(w1700Q/5000)
private theorem w1700BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1700BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1700BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1700BasePrime331 : Nat.Prime 331 := by norm_num
private theorem w1700BasePrime1753 : Nat.Prime 1753 := by norm_num
private theorem w1700BasePrime1527199577 : Nat.Prime 1527199577 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(7,1),(47,1),(331,1),(1753,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1700BasePrime2 | exact w1700BasePrime7 | exact w1700BasePrime47 | exact w1700BasePrime331 | exact w1700BasePrime1753
  · decide +kernel
theorem w1700PrimeP : w1700P.Prime := w1700BasePrime1527199577
theorem w1700PrimeQ : w1700Q.Prime :=
  companion_pair_pocklington w1700P 388 w1700Q w1700N 17 11840 w1700PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1700Window : intervalExcluded (w1700Q+1) w1700U :=
  prime_power_adjacent_window_both w1700Q 0 w1700P 387 w1700Q w1700U 2 5
    w1700PrimeQ w1700PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1700Complete : intervalExcluded 2 w1700U :=
  intervalExcluded_join _ _ _ _ w1699Complete w1700Window (by decide +kernel)
theorem gap_at_least_three_w1700 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1700U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1700Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1700PrimeQ
#print axioms w1700Window
#print axioms gap_at_least_three_w1700
end Erdos287
