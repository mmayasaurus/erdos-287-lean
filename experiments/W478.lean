module
public import W477
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w478P : Nat := 3491099
def w478H : Nat := w478P^510
def w478N : Nat := 2*w478H
def w478Q : Nat := w478N-1
def w478U : Nat := 13590*(w478Q/5000)
private theorem w478BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w478BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w478BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w478BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w478BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w478BasePrime3491099 : Nat.Prime 3491099 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,1),(19,1),(37,1),(191,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w478BasePrime2 | exact w478BasePrime13 | exact w478BasePrime19 | exact w478BasePrime37 | exact w478BasePrime191
  · decide +kernel
theorem w478PrimeP : w478P.Prime := w478BasePrime3491099
theorem w478PrimeQ : w478Q.Prime :=
  companion_pair_pocklington w478P 510 w478Q w478N 15 11087 w478PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w478Window : intervalExcluded (w478Q+1) w478U :=
  prime_power_adjacent_window_both w478Q 0 w478P 509 w478Q w478U 2 5
    w478PrimeQ w478PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w478Complete : intervalExcluded 2 w478U :=
  intervalExcluded_join _ _ _ _ w477Complete w478Window (by decide +kernel)
theorem gap_at_least_three_w478 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w478U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w478Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w478PrimeQ
#print axioms w478Window
#print axioms gap_at_least_three_w478
end Erdos287
