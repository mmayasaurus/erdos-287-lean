module
public import W1453
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1454P : Nat := 9805643
def w1454H : Nat := w1454P^503
def w1454N : Nat := 6*w1454H
def w1454Q : Nat := w1454N-1
def w1454U : Nat := 13590*(w1454Q/5000)
private theorem w1454BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1454BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1454BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1454BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1454BasePrime1553 : Nat.Prime 1553 := by norm_num
private theorem w1454BasePrime9805643 : Nat.Prime 9805643 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(11,1),(41,1),(1553,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1454BasePrime2 | exact w1454BasePrime7 | exact w1454BasePrime11 | exact w1454BasePrime41 | exact w1454BasePrime1553
  · decide +kernel
theorem w1454PrimeP : w1454P.Prime := w1454BasePrime9805643
theorem w1454PrimeQ : w1454Q.Prime :=
  companion_pair_pocklington w1454P 503 w1454Q w1454N 4 11686 w1454PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1454Window : intervalExcluded (w1454Q+1) w1454U :=
  prime_power_adjacent_window_both w1454Q 0 w1454P 502 w1454Q w1454U 2 16
    w1454PrimeQ w1454PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1454Complete : intervalExcluded 2 w1454U :=
  intervalExcluded_join _ _ _ _ w1453Complete w1454Window (by decide +kernel)
theorem gap_at_least_three_w1454 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1454U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1454Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1454PrimeQ
#print axioms w1454Window
#print axioms gap_at_least_three_w1454
end Erdos287
