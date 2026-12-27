module
public import W877
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w878P : Nat := 4744029345527
def w878H : Nat := w878P^269
def w878N : Nat := 6*w878H
def w878Q : Nat := w878N-1
def w878U : Nat := 13590*(w878Q/5000)
private theorem w878BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w878BasePrime631 : Nat.Prime 631 := by norm_num
private theorem w878BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w878BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w878BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w878BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w878BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w878BasePrime134254849 : Nat.Prime 134254849 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=38) (factorization:=[(2,8),(3,1),(7,1),(13,1),(17,1),(113,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w878BasePrime2 | exact w878BasePrime3 | exact w878BasePrime7 | exact w878BasePrime13 | exact w878BasePrime17 | exact w878BasePrime113
  · decide +kernel
private theorem w878BasePrime3759135773 : Nat.Prime 3759135773 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(134254849,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w878BasePrime2 | exact w878BasePrime7 | exact w878BasePrime134254849
  · decide +kernel
private theorem w878BasePrime4744029345527 : Nat.Prime 4744029345527 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(631,1),(3759135773,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w878BasePrime2 | exact w878BasePrime631 | exact w878BasePrime3759135773
  · decide +kernel
theorem w878PrimeP : w878P.Prime := w878BasePrime4744029345527
theorem w878PrimeQ : w878Q.Prime :=
  companion_pair_pocklington w878P 269 w878Q w878N 4 11331 w878PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w878Window : intervalExcluded (w878Q+1) w878U :=
  prime_power_adjacent_window_both w878Q 0 w878P 268 w878Q w878U 2 16
    w878PrimeQ w878PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w878Complete : intervalExcluded 2 w878U :=
  intervalExcluded_join _ _ _ _ w877Complete w878Window (by decide +kernel)
theorem gap_at_least_three_w878 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w878U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w878Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w878PrimeQ
#print axioms w878Window
#print axioms gap_at_least_three_w878
end Erdos287
