module
public import W650
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w651P : Nat := 3922519
def w651H : Nat := w651P^511
def w651N : Nat := 2*w651H
def w651Q : Nat := w651N-1
def w651U : Nat := 13590*(w651Q/5000)
private theorem w651BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w651BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w651BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w651BasePrime17669 : Nat.Prime 17669 := by norm_num
private theorem w651BasePrime3922519 : Nat.Prime 3922519 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(37,1),(17669,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w651BasePrime2 | exact w651BasePrime3 | exact w651BasePrime37 | exact w651BasePrime17669
  · decide +kernel
theorem w651PrimeP : w651P.Prime := w651BasePrime3922519
theorem w651PrimeQ : w651Q.Prime :=
  companion_pair_pocklington w651P 511 w651Q w651N 3 11195 w651PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w651Window : intervalExcluded (w651Q+1) w651U :=
  prime_power_adjacent_window_both w651Q 0 w651P 510 w651Q w651U 2 5
    w651PrimeQ w651PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w651Complete : intervalExcluded 2 w651U :=
  intervalExcluded_join _ _ _ _ w650Complete w651Window (by decide +kernel)
theorem gap_at_least_three_w651 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w651U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w651Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w651PrimeQ
#print axioms w651Window
#print axioms gap_at_least_three_w651
end Erdos287
