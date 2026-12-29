module
public import W1236
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1237P : Nat := 833097263
def w1237H : Nat := w1237P^390
def w1237N : Nat := 6*w1237H
def w1237Q : Nat := w1237N-1
def w1237U : Nat := 13590*(w1237Q/5000)
private theorem w1237BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1237BasePrime10253 : Nat.Prime 10253 := by norm_num
private theorem w1237BasePrime40627 : Nat.Prime 40627 := by norm_num
private theorem w1237BasePrime833097263 : Nat.Prime 833097263 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(10253,1),(40627,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1237BasePrime2 | exact w1237BasePrime10253 | exact w1237BasePrime40627
  · decide +kernel
theorem w1237PrimeP : w1237P.Prime := w1237BasePrime833097263
theorem w1237PrimeQ : w1237Q.Prime :=
  companion_pair_pocklington w1237P 390 w1237Q w1237N 3 11561 w1237PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1237Window : intervalExcluded (w1237Q+1) w1237U :=
  prime_power_adjacent_window_both w1237Q 0 w1237P 389 w1237Q w1237U 2 16
    w1237PrimeQ w1237PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1237Complete : intervalExcluded 2 w1237U :=
  intervalExcluded_join _ _ _ _ w1236Complete w1237Window (by decide +kernel)
theorem gap_at_least_three_w1237 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1237U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1237Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1237PrimeQ
#print axioms w1237Window
#print axioms gap_at_least_three_w1237
end Erdos287
