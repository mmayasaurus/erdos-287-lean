module
public import W911
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w912P : Nat := 15881189711
def w912H : Nat := w912P^335
def w912N : Nat := 4*w912H
def w912Q : Nat := w912N-1
def w912U : Nat := 13590*(w912Q/5000)
private theorem w912BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w912BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w912BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w912BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w912BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w912BasePrime21193 : Nat.Prime 21193 := by norm_num
private theorem w912BasePrime4916777 : Nat.Prime 4916777 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(29,1),(21193,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w912BasePrime2 | exact w912BasePrime29 | exact w912BasePrime21193
  · decide +kernel
private theorem w912BasePrime15881189711 : Nat.Prime 15881189711 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(17,1),(19,1),(4916777,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w912BasePrime2 | exact w912BasePrime5 | exact w912BasePrime17 | exact w912BasePrime19 | exact w912BasePrime4916777
  · decide +kernel
theorem w912PrimeP : w912P.Prime := w912BasePrime15881189711
theorem w912PrimeQ : w912Q.Prime :=
  companion_pair_pocklington w912P 335 w912Q w912N 3 11356 w912PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w912Window : intervalExcluded (w912Q+1) w912U :=
  prime_power_adjacent_window_both w912Q 0 w912P 334 w912Q w912U 2 10
    w912PrimeQ w912PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w912Complete : intervalExcluded 2 w912U :=
  intervalExcluded_join _ _ _ _ w911Complete w912Window (by decide +kernel)
theorem gap_at_least_three_w912 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w912U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w912Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w912PrimeQ
#print axioms w912Window
#print axioms gap_at_least_three_w912
end Erdos287
