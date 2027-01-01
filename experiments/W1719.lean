module
public import W1718
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1719P : Nat := 25867147825637
def w1719H : Nat := w1719P^266
def w1719N : Nat := 6*w1719H
def w1719Q : Nat := w1719N-1
def w1719U : Nat := 13590*(w1719Q/5000)
private theorem w1719BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1719BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1719BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w1719BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w1719BasePrime157 : Nat.Prime 157 := by norm_num
private theorem w1719BasePrime195089 : Nat.Prime 195089 := by norm_num
private theorem w1719BasePrime25867147825637 : Nat.Prime 25867147825637 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(109,1),(149,1),(157,1),(195089,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1719BasePrime2 | exact w1719BasePrime13 | exact w1719BasePrime109 | exact w1719BasePrime149 | exact w1719BasePrime157 | exact w1719BasePrime195089
  · decide +kernel
theorem w1719PrimeP : w1719P.Prime := w1719BasePrime25867147825637
theorem w1719PrimeQ : w1719Q.Prime :=
  companion_pair_pocklington w1719P 266 w1719Q w1719N 3 11856 w1719PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1719Window : intervalExcluded (w1719Q+1) w1719U :=
  prime_power_adjacent_window_both w1719Q 0 w1719P 265 w1719Q w1719U 2 16
    w1719PrimeQ w1719PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1719Complete : intervalExcluded 2 w1719U :=
  intervalExcluded_join _ _ _ _ w1718Complete w1719Window (by decide +kernel)
theorem gap_at_least_three_w1719 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1719U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1719Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1719PrimeQ
#print axioms w1719Window
#print axioms gap_at_least_three_w1719
end Erdos287
