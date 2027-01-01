module
public import W1680
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1681P : Nat := 19077193211207
def w1681H : Nat := w1681P^268
def w1681N : Nat := 8*w1681H
def w1681Q : Nat := w1681N-1
def w1681U : Nat := 13590*(w1681Q/5000)
private theorem w1681BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1681BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1681BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1681BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1681BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1681BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1681BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1681BasePrime2861 : Nat.Prime 2861 := by norm_num
private theorem w1681BasePrime5807831 : Nat.Prime 5807831 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(7,1),(29,1),(2861,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1681BasePrime2 | exact w1681BasePrime5 | exact w1681BasePrime7 | exact w1681BasePrime29 | exact w1681BasePrime2861
  · decide +kernel
private theorem w1681BasePrime11615663 : Nat.Prime 11615663 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(5807831,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1681BasePrime2 | exact w1681BasePrime5807831
  · decide +kernel
private theorem w1681BasePrime15611451073 : Nat.Prime 15611451073 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=15) (factorization:=[(2,6),(3,1),(7,1),(11615663,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1681BasePrime2 | exact w1681BasePrime3 | exact w1681BasePrime7 | exact w1681BasePrime11615663
  · decide +kernel
private theorem w1681BasePrime19077193211207 : Nat.Prime 19077193211207 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(13,1),(47,1),(15611451073,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1681BasePrime2 | exact w1681BasePrime13 | exact w1681BasePrime47 | exact w1681BasePrime15611451073
  · decide +kernel
theorem w1681PrimeP : w1681P.Prime := w1681BasePrime19077193211207
theorem w1681PrimeQ : w1681Q.Prime :=
  companion_pair_pocklington w1681P 268 w1681Q w1681N 3 11828 w1681PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1681Window : intervalExcluded (w1681Q+1) w1681U :=
  prime_power_adjacent_window_both w1681Q 0 w1681P 267 w1681Q w1681U 2 21
    w1681PrimeQ w1681PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1681Complete : intervalExcluded 2 w1681U :=
  intervalExcluded_join _ _ _ _ w1680Complete w1681Window (by decide +kernel)
theorem gap_at_least_three_w1681 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1681U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1681Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1681PrimeQ
#print axioms w1681Window
#print axioms gap_at_least_three_w1681
end Erdos287
