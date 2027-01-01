module
public import W1485
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1486P : Nat := 3486848861
def w1486H : Nat := w1486P^369
def w1486N : Nat := 4*w1486H
def w1486Q : Nat := w1486N-1
def w1486U : Nat := 13590*(w1486Q/5000)
private theorem w1486BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1486BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1486BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1486BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1486BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1486BasePrime5693 : Nat.Prime 5693 := by norm_num
private theorem w1486BasePrime15849313 : Nat.Prime 15849313 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,1),(29,1),(5693,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1486BasePrime2 | exact w1486BasePrime3 | exact w1486BasePrime29 | exact w1486BasePrime5693
  · decide +kernel
private theorem w1486BasePrime3486848861 : Nat.Prime 3486848861 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(11,1),(15849313,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1486BasePrime2 | exact w1486BasePrime5 | exact w1486BasePrime11 | exact w1486BasePrime15849313
  · decide +kernel
theorem w1486PrimeP : w1486P.Prime := w1486BasePrime3486848861
theorem w1486PrimeQ : w1486Q.Prime :=
  companion_pair_pocklington w1486P 369 w1486Q w1486N 3 11701 w1486PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1486Window : intervalExcluded (w1486Q+1) w1486U :=
  prime_power_adjacent_window_both w1486Q 0 w1486P 368 w1486Q w1486U 2 10
    w1486PrimeQ w1486PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1486Complete : intervalExcluded 2 w1486U :=
  intervalExcluded_join _ _ _ _ w1485Complete w1486Window (by decide +kernel)
theorem gap_at_least_three_w1486 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1486U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1486Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1486PrimeQ
#print axioms w1486Window
#print axioms gap_at_least_three_w1486
end Erdos287
