module
public import W613
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w614P : Nat := 2789056426973
def w614H : Nat := w614P^270
def w614N : Nat := 6*w614H
def w614Q : Nat := w614N-1
def w614U : Nat := 13590*(w614Q/5000)
private theorem w614BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w614BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w614BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w614BasePrime929 : Nat.Prime 929 := by norm_num
private theorem w614BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w614BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w614BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w614BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w614BasePrime1985591 : Nat.Prime 1985591 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(23,1),(89,1),(97,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w614BasePrime2 | exact w614BasePrime5 | exact w614BasePrime23 | exact w614BasePrime89 | exact w614BasePrime97
  · decide +kernel
private theorem w614BasePrime697264106743 : Nat.Prime 697264106743 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(7,1),(929,1),(1985591,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w614BasePrime2 | exact w614BasePrime3 | exact w614BasePrime7 | exact w614BasePrime929 | exact w614BasePrime1985591
  · decide +kernel
private theorem w614BasePrime2789056426973 : Nat.Prime 2789056426973 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(697264106743,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w614BasePrime2 | exact w614BasePrime697264106743
  · decide +kernel
theorem w614PrimeP : w614P.Prime := w614BasePrime2789056426973
theorem w614PrimeQ : w614Q.Prime :=
  companion_pair_pocklington w614P 270 w614Q w614N 3 11167 w614PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w614Window : intervalExcluded (w614Q+1) w614U :=
  prime_power_adjacent_window_both w614Q 0 w614P 269 w614Q w614U 2 16
    w614PrimeQ w614PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w614Complete : intervalExcluded 2 w614U :=
  intervalExcluded_join _ _ _ _ w613Complete w614Window (by decide +kernel)
theorem gap_at_least_three_w614 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w614U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w614Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w614PrimeQ
#print axioms w614Window
#print axioms gap_at_least_three_w614
end Erdos287
