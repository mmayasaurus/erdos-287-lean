module
public import W843
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w844P : Nat := 3618303113
def w844H : Nat := w844P^356
def w844N : Nat := 8*w844H
def w844Q : Nat := w844N-1
def w844U : Nat := 13590*(w844Q/5000)
private theorem w844BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w844BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w844BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w844BasePrime271 : Nat.Prime 271 := by norm_num
private theorem w844BasePrime1049 : Nat.Prime 1049 := by norm_num
private theorem w844BasePrime3618303113 : Nat.Prime 3618303113 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(37,1),(43,1),(271,1),(1049,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w844BasePrime2 | exact w844BasePrime37 | exact w844BasePrime43 | exact w844BasePrime271 | exact w844BasePrime1049
  · decide +kernel
theorem w844PrimeP : w844P.Prime := w844BasePrime3618303113
theorem w844PrimeQ : w844Q.Prime :=
  companion_pair_pocklington w844P 356 w844Q w844N 3 11308 w844PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w844Window : intervalExcluded (w844Q+1) w844U :=
  prime_power_adjacent_window_both w844Q 0 w844P 355 w844Q w844U 2 21
    w844PrimeQ w844PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w844Complete : intervalExcluded 2 w844U :=
  intervalExcluded_join _ _ _ _ w843Complete w844Window (by decide +kernel)
theorem gap_at_least_three_w844 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w844U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w844Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w844PrimeQ
#print axioms w844Window
#print axioms gap_at_least_three_w844
end Erdos287
