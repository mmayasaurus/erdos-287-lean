module
public import W1341
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1342P : Nat := 9764415293
def w1342H : Nat := w1342P^350
def w1342N : Nat := 6*w1342H
def w1342Q : Nat := w1342N-1
def w1342U : Nat := 13590*(w1342Q/5000)
private theorem w1342BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1342BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1342BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1342BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1342BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1342BasePrime6287 : Nat.Prime 6287 := by norm_num
private theorem w1342BasePrime65975779 : Nat.Prime 65975779 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(11,1),(53,1),(6287,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1342BasePrime2 | exact w1342BasePrime3 | exact w1342BasePrime11 | exact w1342BasePrime53 | exact w1342BasePrime6287
  · decide +kernel
private theorem w1342BasePrime9764415293 : Nat.Prime 9764415293 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(37,1),(65975779,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1342BasePrime2 | exact w1342BasePrime37 | exact w1342BasePrime65975779
  · decide +kernel
theorem w1342PrimeP : w1342P.Prime := w1342BasePrime9764415293
theorem w1342PrimeQ : w1342Q.Prime :=
  companion_pair_pocklington w1342P 350 w1342Q w1342N 3 11619 w1342PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1342Window : intervalExcluded (w1342Q+1) w1342U :=
  prime_power_adjacent_window_both w1342Q 0 w1342P 349 w1342Q w1342U 2 16
    w1342PrimeQ w1342PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1342Complete : intervalExcluded 2 w1342U :=
  intervalExcluded_join _ _ _ _ w1341Complete w1342Window (by decide +kernel)
theorem gap_at_least_three_w1342 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1342U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1342Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1342PrimeQ
#print axioms w1342Window
#print axioms gap_at_least_three_w1342
end Erdos287
