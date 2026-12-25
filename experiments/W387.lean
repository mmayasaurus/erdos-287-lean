module
public import W386
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w387P : Nat := 3072929
def w387H : Nat := w387P^512
def w387N : Nat := 2*w387H
def w387Q : Nat := w387N-1
def w387U : Nat := 13590*(w387Q/5000)
private theorem w387BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w387BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w387BasePrime881 : Nat.Prime 881 := by norm_num
private theorem w387BasePrime3072929 : Nat.Prime 3072929 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(109,1),(881,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w387BasePrime2 | exact w387BasePrime109 | exact w387BasePrime881
  · decide +kernel
theorem w387PrimeP : w387P.Prime := w387BasePrime3072929
theorem w387PrimeQ : w387Q.Prime :=
  companion_pair_pocklington w387P 512 w387Q w387N 9 11037 w387PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w387Window : intervalExcluded (w387Q+1) w387U :=
  prime_power_adjacent_window_both w387Q 0 w387P 511 w387Q w387U 2 5
    w387PrimeQ w387PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w387Complete : intervalExcluded 2 w387U :=
  intervalExcluded_join _ _ _ _ w386Complete w387Window (by decide +kernel)
theorem gap_at_least_three_w387 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w387U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w387Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w387PrimeQ
#print axioms w387Window
#print axioms gap_at_least_three_w387
end Erdos287
