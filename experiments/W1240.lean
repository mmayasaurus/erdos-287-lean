module
public import W1239
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1240P : Nat := 30775913507861
def w1240H : Nat := w1240P^258
def w1240N : Nat := 2*w1240H
def w1240Q : Nat := w1240N-1
def w1240U : Nat := 13590*(w1240Q/5000)
private theorem w1240BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1240BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1240BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1240BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w1240BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1240BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1240BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1240BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1240BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1240BasePrime12779209 : Nat.Prime 12779209 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,3),(3,4),(13,1),(37,1),(41,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1240BasePrime2 | exact w1240BasePrime3 | exact w1240BasePrime13 | exact w1240BasePrime37 | exact w1240BasePrime41
  · decide +kernel
private theorem w1240BasePrime536726779 : Nat.Prime 536726779 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(7,1),(12779209,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1240BasePrime2 | exact w1240BasePrime3 | exact w1240BasePrime7 | exact w1240BasePrime12779209
  · decide +kernel
private theorem w1240BasePrime30775913507861 : Nat.Prime 30775913507861 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(5,1),(47,1),(61,1),(536726779,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1240BasePrime2 | exact w1240BasePrime5 | exact w1240BasePrime47 | exact w1240BasePrime61 | exact w1240BasePrime536726779
  · decide +kernel
theorem w1240PrimeP : w1240P.Prime := w1240BasePrime30775913507861
theorem w1240PrimeQ : w1240Q.Prime :=
  companion_pair_pocklington w1240P 258 w1240Q w1240N 9 11563 w1240PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1240Window : intervalExcluded (w1240Q+1) w1240U :=
  prime_power_adjacent_window_both w1240Q 0 w1240P 257 w1240Q w1240U 2 5
    w1240PrimeQ w1240PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1240Complete : intervalExcluded 2 w1240U :=
  intervalExcluded_join _ _ _ _ w1239Complete w1240Window (by decide +kernel)
theorem gap_at_least_three_w1240 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1240U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1240Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1240PrimeQ
#print axioms w1240Window
#print axioms gap_at_least_three_w1240
end Erdos287
