module
public import W1151
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1152P : Nat := 27205603
def w1152H : Nat := w1152P^466
def w1152N : Nat := 2*w1152H
def w1152Q : Nat := w1152N-1
def w1152U : Nat := 13590*(w1152Q/5000)
private theorem w1152BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1152BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1152BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1152BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1152BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1152BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w1152BasePrime4534267 : Nat.Prime 4534267 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(11,1),(23,1),(29,1),(103,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1152BasePrime2 | exact w1152BasePrime3 | exact w1152BasePrime11 | exact w1152BasePrime23 | exact w1152BasePrime29 | exact w1152BasePrime103
  · decide +kernel
private theorem w1152BasePrime27205603 : Nat.Prime 27205603 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(4534267,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1152BasePrime2 | exact w1152BasePrime3 | exact w1152BasePrime4534267
  · decide +kernel
theorem w1152PrimeP : w1152P.Prime := w1152BasePrime27205603
theorem w1152PrimeQ : w1152Q.Prime :=
  companion_pair_pocklington w1152P 466 w1152Q w1152N 3 11511 w1152PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1152Window : intervalExcluded (w1152Q+1) w1152U :=
  prime_power_adjacent_window_both w1152Q 0 w1152P 465 w1152Q w1152U 2 5
    w1152PrimeQ w1152PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1152Complete : intervalExcluded 2 w1152U :=
  intervalExcluded_join _ _ _ _ w1151Complete w1152Window (by decide +kernel)
theorem gap_at_least_three_w1152 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1152U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1152Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1152PrimeQ
#print axioms w1152Window
#print axioms gap_at_least_three_w1152
end Erdos287
