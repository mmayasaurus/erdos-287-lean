module
public import W973
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w974P : Nat := 6395867
def w974H : Nat := w974P^504
def w974N : Nat := 2*w974H
def w974Q : Nat := w974N-1
def w974U : Nat := 13590*(w974Q/5000)
private theorem w974BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w974BasePrime157 : Nat.Prime 157 := by norm_num
private theorem w974BasePrime20369 : Nat.Prime 20369 := by norm_num
private theorem w974BasePrime6395867 : Nat.Prime 6395867 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(157,1),(20369,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w974BasePrime2 | exact w974BasePrime157 | exact w974BasePrime20369
  · decide +kernel
theorem w974PrimeP : w974P.Prime := w974BasePrime6395867
theorem w974PrimeQ : w974Q.Prime :=
  companion_pair_pocklington w974P 504 w974Q w974N 9 11397 w974PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w974Window : intervalExcluded (w974Q+1) w974U :=
  prime_power_adjacent_window_both w974Q 0 w974P 503 w974Q w974U 2 5
    w974PrimeQ w974PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w974Complete : intervalExcluded 2 w974U :=
  intervalExcluded_join _ _ _ _ w973Complete w974Window (by decide +kernel)
theorem gap_at_least_three_w974 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w974U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w974Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w974PrimeQ
#print axioms w974Window
#print axioms gap_at_least_three_w974
end Erdos287
