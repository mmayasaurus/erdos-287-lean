module
public import W259
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w260P : Nat := 37929103
def w260H : Nat := w260P^435
def w260N : Nat := 2*w260H
def w260Q : Nat := w260N-1
def w260U : Nat := 13590*(w260Q/5000)
private theorem w260BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w260BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w260BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w260BasePrime94351 : Nat.Prime 94351 := by norm_num
private theorem w260BasePrime37929103 : Nat.Prime 37929103 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(67,1),(94351,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w260BasePrime2 | exact w260BasePrime3 | exact w260BasePrime67 | exact w260BasePrime94351
  · decide +kernel
theorem w260PrimeP : w260P.Prime := w260BasePrime37929103
theorem w260PrimeQ : w260Q.Prime :=
  companion_pair_pocklington w260P 435 w260Q w260N 3 10954 w260PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w260Window : intervalExcluded (w260Q+1) w260U :=
  prime_power_adjacent_window_both w260Q 0 w260P 434 w260Q w260U 2 5
    w260PrimeQ w260PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w260Complete : intervalExcluded 2 w260U :=
  intervalExcluded_join _ _ _ _ w259Complete w260Window (by decide +kernel)
theorem gap_at_least_three_w260 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w260U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w260Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w260PrimeQ
#print axioms w260Window
#print axioms gap_at_least_three_w260
end Erdos287
