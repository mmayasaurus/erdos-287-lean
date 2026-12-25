module
public import W448
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w449P : Nat := 10393945825271
def w449H : Nat := w449P^256
def w449N : Nat := 2*w449H
def w449Q : Nat := w449N-1
def w449U : Nat := 13590*(w449Q/5000)
private theorem w449BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w449BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w449BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w449BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w449BasePrime1439 : Nat.Prime 1439 := by norm_num
private theorem w449BasePrime964357 : Nat.Prime 964357 := by norm_num
private theorem w449BasePrime10393945825271 : Nat.Prime 10393945825271 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(7,1),(107,1),(1439,1),(964357,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w449BasePrime2 | exact w449BasePrime5 | exact w449BasePrime7 | exact w449BasePrime107 | exact w449BasePrime1439 | exact w449BasePrime964357
  · decide +kernel
theorem w449PrimeP : w449P.Prime := w449BasePrime10393945825271
theorem w449PrimeQ : w449Q.Prime :=
  companion_pair_pocklington w449P 256 w449Q w449N 17 11072 w449PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w449Window : intervalExcluded (w449Q+1) w449U :=
  prime_power_adjacent_window_both w449Q 0 w449P 255 w449Q w449U 2 5
    w449PrimeQ w449PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w449Complete : intervalExcluded 2 w449U :=
  intervalExcluded_join _ _ _ _ w448Complete w449Window (by decide +kernel)
theorem gap_at_least_three_w449 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w449U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w449Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w449PrimeQ
#print axioms w449Window
#print axioms gap_at_least_three_w449
end Erdos287
