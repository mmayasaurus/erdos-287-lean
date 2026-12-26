module
public import W777
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w778P : Nat := 168139775807
def w778H : Nat := w778P^302
def w778N : Nat := 8*w778H
def w778Q : Nat := w778N-1
def w778U : Nat := 13590*(w778Q/5000)
private theorem w778BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w778BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w778BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w778BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w778BasePrime461 : Nat.Prime 461 := by norm_num
private theorem w778BasePrime84069887903 : Nat.Prime 84069887903 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(7,3),(11,2),(13,3),(461,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w778BasePrime2 | exact w778BasePrime7 | exact w778BasePrime11 | exact w778BasePrime13 | exact w778BasePrime461
  · decide +kernel
private theorem w778BasePrime168139775807 : Nat.Prime 168139775807 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(84069887903,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w778BasePrime2 | exact w778BasePrime84069887903
  · decide +kernel
theorem w778PrimeP : w778P.Prime := w778BasePrime168139775807
theorem w778PrimeQ : w778Q.Prime :=
  companion_pair_pocklington w778P 302 w778Q w778N 4 11266 w778PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w778Window : intervalExcluded (w778Q+1) w778U :=
  prime_power_adjacent_window_both w778Q 0 w778P 301 w778Q w778U 2 21
    w778PrimeQ w778PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w778Complete : intervalExcluded 2 w778U :=
  intervalExcluded_join _ _ _ _ w777Complete w778Window (by decide +kernel)
theorem gap_at_least_three_w778 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w778U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w778Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w778PrimeQ
#print axioms w778Window
#print axioms gap_at_least_three_w778
end Erdos287
