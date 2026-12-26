module
public import W714
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w715P : Nat := 79965623341
def w715H : Nat := w715P^310
def w715N : Nat := 8*w715H
def w715Q : Nat := w715N-1
def w715U : Nat := 13590*(w715Q/5000)
private theorem w715BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w715BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w715BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w715BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w715BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w715BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w715BasePrime379 : Nat.Prime 379 := by norm_num
private theorem w715BasePrime1621363 : Nat.Prime 1621363 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(23,1),(31,1),(379,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w715BasePrime2 | exact w715BasePrime3 | exact w715BasePrime23 | exact w715BasePrime31 | exact w715BasePrime379
  · decide +kernel
private theorem w715BasePrime444253463 : Nat.Prime 444253463 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(137,1),(1621363,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w715BasePrime2 | exact w715BasePrime137 | exact w715BasePrime1621363
  · decide +kernel
private theorem w715BasePrime79965623341 : Nat.Prime 79965623341 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(5,1),(444253463,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w715BasePrime2 | exact w715BasePrime3 | exact w715BasePrime5 | exact w715BasePrime444253463
  · decide +kernel
theorem w715PrimeP : w715P.Prime := w715BasePrime79965623341
theorem w715PrimeQ : w715Q.Prime :=
  companion_pair_pocklington w715P 310 w715Q w715N 3 11232 w715PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w715Window : intervalExcluded (w715Q+1) w715U :=
  prime_power_adjacent_window_both w715Q 0 w715P 309 w715Q w715U 2 21
    w715PrimeQ w715PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w715Complete : intervalExcluded 2 w715U :=
  intervalExcluded_join _ _ _ _ w714Complete w715Window (by decide +kernel)
theorem gap_at_least_three_w715 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w715U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w715Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w715PrimeQ
#print axioms w715Window
#print axioms gap_at_least_three_w715
end Erdos287
