module
public import W1183
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1184P : Nat := 5161044539017
def w1184H : Nat := w1184P^273
def w1184N : Nat := 2*w1184H
def w1184Q : Nat := w1184N-1
def w1184U : Nat := 13590*(w1184Q/5000)
private theorem w1184BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1184BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1184BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1184BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1184BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1184BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1184BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w1184BasePrime541 : Nat.Prime 541 := by norm_num
private theorem w1184BasePrime1420667 : Nat.Prime 1420667 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,1),(101,1),(541,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1184BasePrime2 | exact w1184BasePrime13 | exact w1184BasePrime101 | exact w1184BasePrime541
  · decide +kernel
private theorem w1184BasePrime71681174153 : Nat.Prime 71681174153 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(7,1),(17,1),(53,1),(1420667,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1184BasePrime2 | exact w1184BasePrime7 | exact w1184BasePrime17 | exact w1184BasePrime53 | exact w1184BasePrime1420667
  · decide +kernel
private theorem w1184BasePrime5161044539017 : Nat.Prime 5161044539017 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(71681174153,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1184BasePrime2 | exact w1184BasePrime3 | exact w1184BasePrime71681174153
  · decide +kernel
theorem w1184PrimeP : w1184P.Prime := w1184BasePrime5161044539017
theorem w1184PrimeQ : w1184Q.Prime :=
  companion_pair_pocklington w1184P 273 w1184Q w1184N 3 11532 w1184PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1184Window : intervalExcluded (w1184Q+1) w1184U :=
  prime_power_adjacent_window_both w1184Q 0 w1184P 272 w1184Q w1184U 2 5
    w1184PrimeQ w1184PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1184Complete : intervalExcluded 2 w1184U :=
  intervalExcluded_join _ _ _ _ w1183Complete w1184Window (by decide +kernel)
theorem gap_at_least_three_w1184 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1184U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1184Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1184PrimeQ
#print axioms w1184Window
#print axioms gap_at_least_three_w1184
end Erdos287
