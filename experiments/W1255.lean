module
public import W1254
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1255P : Nat := 580966782763
def w1255H : Nat := w1255P^296
def w1255N : Nat := 2*w1255H
def w1255Q : Nat := w1255N-1
def w1255U : Nat := 13590*(w1255Q/5000)
private theorem w1255BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1255BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1255BasePrime263 : Nat.Prime 263 := by norm_num
private theorem w1255BasePrime3571 : Nat.Prime 3571 := by norm_num
private theorem w1255BasePrime103099 : Nat.Prime 103099 := by norm_num
private theorem w1255BasePrime580966782763 : Nat.Prime 580966782763 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(263,1),(3571,1),(103099,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1255BasePrime2 | exact w1255BasePrime3 | exact w1255BasePrime263 | exact w1255BasePrime3571 | exact w1255BasePrime103099
  · decide +kernel
theorem w1255PrimeP : w1255P.Prime := w1255BasePrime580966782763
theorem w1255PrimeQ : w1255Q.Prime :=
  companion_pair_pocklington w1255P 296 w1255Q w1255N 5 11570 w1255PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1255Window : intervalExcluded (w1255Q+1) w1255U :=
  prime_power_adjacent_window_both w1255Q 0 w1255P 295 w1255Q w1255U 2 5
    w1255PrimeQ w1255PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1255Complete : intervalExcluded 2 w1255U :=
  intervalExcluded_join _ _ _ _ w1254Complete w1255Window (by decide +kernel)
theorem gap_at_least_three_w1255 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1255U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1255Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1255PrimeQ
#print axioms w1255Window
#print axioms gap_at_least_three_w1255
end Erdos287
