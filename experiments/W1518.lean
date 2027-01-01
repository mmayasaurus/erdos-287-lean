module
public import W1517
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1518P : Nat := 23672083117
def w1518H : Nat := w1518P^340
def w1518N : Nat := 8*w1518H
def w1518Q : Nat := w1518N-1
def w1518U : Nat := 13590*(w1518Q/5000)
private theorem w1518BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1518BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1518BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1518BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1518BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1518BasePrime344873 : Nat.Prime 344873 := by norm_num
private theorem w1518BasePrime89666981 : Nat.Prime 89666981 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,2),(5,1),(13,1),(344873,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1518BasePrime2 | exact w1518BasePrime5 | exact w1518BasePrime13 | exact w1518BasePrime344873
  · decide +kernel
private theorem w1518BasePrime179333963 : Nat.Prime 179333963 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(89666981,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1518BasePrime2 | exact w1518BasePrime89666981
  · decide +kernel
private theorem w1518BasePrime23672083117 : Nat.Prime 23672083117 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(11,1),(179333963,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1518BasePrime2 | exact w1518BasePrime3 | exact w1518BasePrime11 | exact w1518BasePrime179333963
  · decide +kernel
theorem w1518PrimeP : w1518P.Prime := w1518BasePrime23672083117
theorem w1518PrimeQ : w1518Q.Prime :=
  companion_pair_pocklington w1518P 340 w1518Q w1518N 3 11722 w1518PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1518Window : intervalExcluded (w1518Q+1) w1518U :=
  prime_power_adjacent_window_both w1518Q 0 w1518P 339 w1518Q w1518U 2 21
    w1518PrimeQ w1518PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1518Complete : intervalExcluded 2 w1518U :=
  intervalExcluded_join _ _ _ _ w1517Complete w1518Window (by decide +kernel)
theorem gap_at_least_three_w1518 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1518U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1518Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1518PrimeQ
#print axioms w1518Window
#print axioms gap_at_least_three_w1518
end Erdos287
