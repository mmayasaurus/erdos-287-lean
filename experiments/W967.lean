module
public import W966
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w967P : Nat := 2426491
def w967H : Nat := w967P^537
def w967N : Nat := 2*w967H
def w967Q : Nat := w967N-1
def w967U : Nat := 13590*(w967Q/5000)
private theorem w967BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w967BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w967BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w967BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w967BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w967BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w967BasePrime2426491 : Nat.Prime 2426491 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,3),(5,1),(11,1),(19,1),(43,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w967BasePrime2 | exact w967BasePrime3 | exact w967BasePrime5 | exact w967BasePrime11 | exact w967BasePrime19 | exact w967BasePrime43
  · decide +kernel
theorem w967PrimeP : w967P.Prime := w967BasePrime2426491
theorem w967PrimeQ : w967Q.Prime :=
  companion_pair_pocklington w967P 537 w967Q w967N 6 11393 w967PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w967Window : intervalExcluded (w967Q+1) w967U :=
  prime_power_adjacent_window_both w967Q 0 w967P 536 w967Q w967U 2 5
    w967PrimeQ w967PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w967Complete : intervalExcluded 2 w967U :=
  intervalExcluded_join _ _ _ _ w966Complete w967Window (by decide +kernel)
theorem gap_at_least_three_w967 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w967U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w967Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w967PrimeQ
#print axioms w967Window
#print axioms gap_at_least_three_w967
end Erdos287
