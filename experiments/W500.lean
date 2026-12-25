module
public import W499
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w500P : Nat := 15851587564529
def w500H : Nat := w500P^253
def w500N : Nat := 6*w500H
def w500Q : Nat := w500N-1
def w500U : Nat := 13590*(w500Q/5000)
private theorem w500BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w500BasePrime49117 : Nat.Prime 49117 := by norm_num
private theorem w500BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w500BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w500BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w500BasePrime2113 : Nat.Prime 2113 := by norm_num
private theorem w500BasePrime20170699 : Nat.Prime 20170699 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(3,1),(37,1),(43,1),(2113,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w500BasePrime2 | exact w500BasePrime3 | exact w500BasePrime37 | exact w500BasePrime43 | exact w500BasePrime2113
  · decide +kernel
private theorem w500BasePrime15851587564529 : Nat.Prime 15851587564529 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(49117,1),(20170699,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w500BasePrime2 | exact w500BasePrime49117 | exact w500BasePrime20170699
  · decide +kernel
theorem w500PrimeP : w500P.Prime := w500BasePrime15851587564529
theorem w500PrimeQ : w500Q.Prime :=
  companion_pair_pocklington w500P 253 w500Q w500N 3 11098 w500PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w500Window : intervalExcluded (w500Q+1) w500U :=
  prime_power_adjacent_window_both w500Q 0 w500P 252 w500Q w500U 2 16
    w500PrimeQ w500PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w500Complete : intervalExcluded 2 w500U :=
  intervalExcluded_join _ _ _ _ w499Complete w500Window (by decide +kernel)
theorem gap_at_least_three_w500 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w500U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w500Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w500PrimeQ
#print axioms w500Window
#print axioms gap_at_least_three_w500
end Erdos287
