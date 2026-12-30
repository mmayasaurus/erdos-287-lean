module
public import W1352
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1353P : Nat := 1796713063
def w1353H : Nat := w1353P^378
def w1353N : Nat := 6*w1353H
def w1353Q : Nat := w1353N-1
def w1353U : Nat := 13590*(w1353Q/5000)
private theorem w1353BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1353BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1353BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w1353BasePrime419 : Nat.Prime 419 := by norm_num
private theorem w1353BasePrime4733 : Nat.Prime 4733 := by norm_num
private theorem w1353BasePrime1796713063 : Nat.Prime 1796713063 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(151,1),(419,1),(4733,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1353BasePrime2 | exact w1353BasePrime3 | exact w1353BasePrime151 | exact w1353BasePrime419 | exact w1353BasePrime4733
  · decide +kernel
theorem w1353PrimeP : w1353P.Prime := w1353BasePrime1796713063
theorem w1353PrimeQ : w1353Q.Prime :=
  companion_pair_pocklington w1353P 378 w1353Q w1353N 3 11625 w1353PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1353Window : intervalExcluded (w1353Q+1) w1353U :=
  prime_power_adjacent_window_both w1353Q 0 w1353P 377 w1353Q w1353U 2 16
    w1353PrimeQ w1353PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1353Complete : intervalExcluded 2 w1353U :=
  intervalExcluded_join _ _ _ _ w1352Complete w1353Window (by decide +kernel)
theorem gap_at_least_three_w1353 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1353U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1353Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1353PrimeQ
#print axioms w1353Window
#print axioms gap_at_least_three_w1353
end Erdos287
