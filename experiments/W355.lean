module
public import W354
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w355P : Nat := 19315817
def w355H : Nat := w355P^455
def w355N : Nat := 6*w355H
def w355Q : Nat := w355N-1
def w355U : Nat := 13590*(w355Q/5000)
private theorem w355BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w355BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w355BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w355BasePrime2351 : Nat.Prime 2351 := by norm_num
private theorem w355BasePrime19315817 : Nat.Prime 19315817 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(13,1),(79,1),(2351,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w355BasePrime2 | exact w355BasePrime13 | exact w355BasePrime79 | exact w355BasePrime2351
  · decide +kernel
theorem w355PrimeP : w355P.Prime := w355BasePrime19315817
theorem w355PrimeQ : w355Q.Prime :=
  companion_pair_pocklington w355P 455 w355Q w355N 3 11017 w355PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w355Window : intervalExcluded (w355Q+1) w355U :=
  prime_power_adjacent_window_both w355Q 0 w355P 454 w355Q w355U 2 16
    w355PrimeQ w355PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w355Complete : intervalExcluded 2 w355U :=
  intervalExcluded_join _ _ _ _ w354Complete w355Window (by decide +kernel)
theorem gap_at_least_three_w355 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w355U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w355Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w355PrimeQ
#print axioms w355Window
#print axioms gap_at_least_three_w355
end Erdos287
