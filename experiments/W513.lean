module
public import W512
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w513P : Nat := 815779933
def w513H : Nat := w513P^375
def w513N : Nat := 2*w513H
def w513Q : Nat := w513N-1
def w513U : Nat := 13590*(w513Q/5000)
private theorem w513BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w513BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w513BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w513BasePrime1901 : Nat.Prime 1901 := by norm_num
private theorem w513BasePrime3251 : Nat.Prime 3251 := by norm_num
private theorem w513BasePrime815779933 : Nat.Prime 815779933 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(11,1),(1901,1),(3251,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w513BasePrime2 | exact w513BasePrime3 | exact w513BasePrime11 | exact w513BasePrime1901 | exact w513BasePrime3251
  · decide +kernel
theorem w513PrimeP : w513P.Prime := w513BasePrime815779933
theorem w513PrimeQ : w513Q.Prime :=
  companion_pair_pocklington w513P 375 w513Q w513N 3 11104 w513PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w513Window : intervalExcluded (w513Q+1) w513U :=
  prime_power_adjacent_window_both w513Q 0 w513P 374 w513Q w513U 2 5
    w513PrimeQ w513PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w513Complete : intervalExcluded 2 w513U :=
  intervalExcluded_join _ _ _ _ w512Complete w513Window (by decide +kernel)
theorem gap_at_least_three_w513 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w513U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w513Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w513PrimeQ
#print axioms w513Window
#print axioms gap_at_least_three_w513
end Erdos287
