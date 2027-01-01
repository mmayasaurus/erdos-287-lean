module
public import W1516
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1517P : Nat := 123180413
def w1517H : Nat := w1517P^436
def w1517N : Nat := 2*w1517H
def w1517Q : Nat := w1517N-1
def w1517U : Nat := 13590*(w1517Q/5000)
private theorem w1517BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1517BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1517BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1517BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w1517BasePrime1303 : Nat.Prime 1303 := by norm_num
private theorem w1517BasePrime30795103 : Nat.Prime 30795103 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,2),(13,1),(101,1),(1303,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1517BasePrime2 | exact w1517BasePrime3 | exact w1517BasePrime13 | exact w1517BasePrime101 | exact w1517BasePrime1303
  · decide +kernel
private theorem w1517BasePrime123180413 : Nat.Prime 123180413 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(30795103,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1517BasePrime2 | exact w1517BasePrime30795103
  · decide +kernel
theorem w1517PrimeP : w1517P.Prime := w1517BasePrime123180413
theorem w1517PrimeQ : w1517Q.Prime :=
  companion_pair_pocklington w1517P 436 w1517Q w1517N 9 11721 w1517PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1517Window : intervalExcluded (w1517Q+1) w1517U :=
  prime_power_adjacent_window_both w1517Q 0 w1517P 435 w1517Q w1517U 2 5
    w1517PrimeQ w1517PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1517Complete : intervalExcluded 2 w1517U :=
  intervalExcluded_join _ _ _ _ w1516Complete w1517Window (by decide +kernel)
theorem gap_at_least_three_w1517 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1517U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1517Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1517PrimeQ
#print axioms w1517Window
#print axioms gap_at_least_three_w1517
end Erdos287
