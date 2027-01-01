module
public import W1665
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1666P : Nat := 11983253740207
def w1666H : Nat := w1666P^272
def w1666N : Nat := 2*w1666H
def w1666Q : Nat := w1666N-1
def w1666U : Nat := 13590*(w1666Q/5000)
private theorem w1666BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1666BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1666BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1666BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1666BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1666BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1666BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w1666BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w1666BasePrime349 : Nat.Prime 349 := by norm_num
private theorem w1666BasePrime517814093 : Nat.Prime 517814093 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(41,1),(83,1),(109,1),(349,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1666BasePrime2 | exact w1666BasePrime41 | exact w1666BasePrime83 | exact w1666BasePrime109 | exact w1666BasePrime349
  · decide +kernel
private theorem w1666BasePrime11983253740207 : Nat.Prime 11983253740207 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(7,1),(19,1),(29,1),(517814093,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1666BasePrime2 | exact w1666BasePrime3 | exact w1666BasePrime7 | exact w1666BasePrime19 | exact w1666BasePrime29 | exact w1666BasePrime517814093
  · decide +kernel
theorem w1666PrimeP : w1666P.Prime := w1666BasePrime11983253740207
theorem w1666PrimeQ : w1666Q.Prime :=
  companion_pair_pocklington w1666P 272 w1666Q w1666N 9 11820 w1666PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1666Window : intervalExcluded (w1666Q+1) w1666U :=
  prime_power_adjacent_window_both w1666Q 0 w1666P 271 w1666Q w1666U 2 5
    w1666PrimeQ w1666PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1666Complete : intervalExcluded 2 w1666U :=
  intervalExcluded_join _ _ _ _ w1665Complete w1666Window (by decide +kernel)
theorem gap_at_least_three_w1666 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1666U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1666Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1666PrimeQ
#print axioms w1666Window
#print axioms gap_at_least_three_w1666
end Erdos287
