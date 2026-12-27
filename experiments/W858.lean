module
public import W857
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w858P : Nat := 98771923
def w858H : Nat := w858P^426
def w858N : Nat := 6*w858H
def w858Q : Nat := w858N-1
def w858U : Nat := 13590*(w858Q/5000)
private theorem w858BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w858BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w858BasePrime241 : Nat.Prime 241 := by norm_num
private theorem w858BasePrime22769 : Nat.Prime 22769 := by norm_num
private theorem w858BasePrime98771923 : Nat.Prime 98771923 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(241,1),(22769,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w858BasePrime2 | exact w858BasePrime3 | exact w858BasePrime241 | exact w858BasePrime22769
  · decide +kernel
theorem w858PrimeP : w858P.Prime := w858BasePrime98771923
theorem w858PrimeQ : w858Q.Prime :=
  companion_pair_pocklington w858P 426 w858Q w858N 3 11318 w858PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w858Window : intervalExcluded (w858Q+1) w858U :=
  prime_power_adjacent_window_both w858Q 0 w858P 425 w858Q w858U 2 16
    w858PrimeQ w858PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w858Complete : intervalExcluded 2 w858U :=
  intervalExcluded_join _ _ _ _ w857Complete w858Window (by decide +kernel)
theorem gap_at_least_three_w858 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w858U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w858Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w858PrimeQ
#print axioms w858Window
#print axioms gap_at_least_three_w858
end Erdos287
