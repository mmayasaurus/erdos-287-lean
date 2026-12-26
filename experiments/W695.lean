module
public import W694
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w695P : Nat := 1679627263
def w695H : Nat := w695P^366
def w695N : Nat := 6*w695H
def w695Q : Nat := w695N-1
def w695U : Nat := 13590*(w695Q/5000)
private theorem w695BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w695BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w695BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w695BasePrime199 : Nat.Prime 199 := by norm_num
private theorem w695BasePrime19813 : Nat.Prime 19813 := by norm_num
private theorem w695BasePrime1679627263 : Nat.Prime 1679627263 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(71,1),(199,1),(19813,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w695BasePrime2 | exact w695BasePrime3 | exact w695BasePrime71 | exact w695BasePrime199 | exact w695BasePrime19813
  · decide +kernel
theorem w695PrimeP : w695P.Prime := w695BasePrime1679627263
theorem w695PrimeQ : w695Q.Prime :=
  companion_pair_pocklington w695P 366 w695Q w695N 3 11220 w695PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w695Window : intervalExcluded (w695Q+1) w695U :=
  prime_power_adjacent_window_both w695Q 0 w695P 365 w695Q w695U 2 16
    w695PrimeQ w695PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w695Complete : intervalExcluded 2 w695U :=
  intervalExcluded_join _ _ _ _ w694Complete w695Window (by decide +kernel)
theorem gap_at_least_three_w695 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w695U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w695Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w695PrimeQ
#print axioms w695Window
#print axioms gap_at_least_three_w695
end Erdos287
