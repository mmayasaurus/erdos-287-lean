module
public import W1232
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1233P : Nat := 4480243
def w1233H : Nat := w1233P^523
def w1233N : Nat := 6*w1233H
def w1233Q : Nat := w1233N-1
def w1233U : Nat := 13590*(w1233Q/5000)
private theorem w1233BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1233BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1233BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1233BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1233BasePrime809 : Nat.Prime 809 := by norm_num
private theorem w1233BasePrime4480243 : Nat.Prime 4480243 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(13,1),(71,1),(809,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1233BasePrime2 | exact w1233BasePrime3 | exact w1233BasePrime13 | exact w1233BasePrime71 | exact w1233BasePrime809
  · decide +kernel
theorem w1233PrimeP : w1233P.Prime := w1233BasePrime4480243
theorem w1233PrimeQ : w1233Q.Prime :=
  companion_pair_pocklington w1233P 523 w1233Q w1233N 4 11560 w1233PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1233Window : intervalExcluded (w1233Q+1) w1233U :=
  prime_power_adjacent_window_both w1233Q 0 w1233P 522 w1233Q w1233U 2 16
    w1233PrimeQ w1233PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1233Complete : intervalExcluded 2 w1233U :=
  intervalExcluded_join _ _ _ _ w1232Complete w1233Window (by decide +kernel)
theorem gap_at_least_three_w1233 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1233U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1233Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1233PrimeQ
#print axioms w1233Window
#print axioms gap_at_least_three_w1233
end Erdos287
