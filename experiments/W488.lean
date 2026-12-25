module
public import W487
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w488P : Nat := 226119918347
def w488H : Nat := w488P^294
def w488N : Nat := 6*w488H
def w488Q : Nat := w488N-1
def w488U : Nat := 13590*(w488Q/5000)
private theorem w488BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w488BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w488BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w488BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w488BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w488BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w488BasePrime1217 : Nat.Prime 1217 := by norm_num
private theorem w488BasePrime3346751 : Nat.Prime 3346751 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,3),(11,1),(1217,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w488BasePrime2 | exact w488BasePrime5 | exact w488BasePrime11 | exact w488BasePrime1217
  · decide +kernel
private theorem w488BasePrime6693503 : Nat.Prime 6693503 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3346751,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w488BasePrime2 | exact w488BasePrime3346751
  · decide +kernel
private theorem w488BasePrime226119918347 : Nat.Prime 226119918347 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(19,1),(127,1),(6693503,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w488BasePrime2 | exact w488BasePrime7 | exact w488BasePrime19 | exact w488BasePrime127 | exact w488BasePrime6693503
  · decide +kernel
theorem w488PrimeP : w488P.Prime := w488BasePrime226119918347
theorem w488PrimeQ : w488Q.Prime :=
  companion_pair_pocklington w488P 294 w488Q w488N 3 11093 w488PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w488Window : intervalExcluded (w488Q+1) w488U :=
  prime_power_adjacent_window_both w488Q 0 w488P 293 w488Q w488U 2 16
    w488PrimeQ w488PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w488Complete : intervalExcluded 2 w488U :=
  intervalExcluded_join _ _ _ _ w487Complete w488Window (by decide +kernel)
theorem gap_at_least_three_w488 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w488U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w488Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w488PrimeQ
#print axioms w488Window
#print axioms gap_at_least_three_w488
end Erdos287
