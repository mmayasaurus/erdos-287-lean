module
public import W962
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w963P : Nat := 48423857
def w963H : Nat := w963P^446
def w963N : Nat := 6*w963H
def w963Q : Nat := w963N-1
def w963U : Nat := 13590*(w963Q/5000)
private theorem w963BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w963BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w963BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w963BasePrime12253 : Nat.Prime 12253 := by norm_num
private theorem w963BasePrime48423857 : Nat.Prime 48423857 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(13,1),(19,1),(12253,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w963BasePrime2 | exact w963BasePrime13 | exact w963BasePrime19 | exact w963BasePrime12253
  · decide +kernel
theorem w963PrimeP : w963P.Prime := w963BasePrime48423857
theorem w963PrimeQ : w963Q.Prime :=
  companion_pair_pocklington w963P 446 w963Q w963N 3 11390 w963PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w963Window : intervalExcluded (w963Q+1) w963U :=
  prime_power_adjacent_window_both w963Q 0 w963P 445 w963Q w963U 2 16
    w963PrimeQ w963PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w963Complete : intervalExcluded 2 w963U :=
  intervalExcluded_join _ _ _ _ w962Complete w963Window (by decide +kernel)
theorem gap_at_least_three_w963 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w963U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w963Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w963PrimeQ
#print axioms w963Window
#print axioms gap_at_least_three_w963
end Erdos287
