module
public import W697
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w698P : Nat := 4871183
def w698H : Nat := w698P^505
def w698N : Nat := 6*w698H
def w698Q : Nat := w698N-1
def w698U : Nat := 13590*(w698Q/5000)
private theorem w698BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w698BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w698BasePrime128189 : Nat.Prime 128189 := by norm_num
private theorem w698BasePrime4871183 : Nat.Prime 4871183 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(19,1),(128189,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w698BasePrime2 | exact w698BasePrime19 | exact w698BasePrime128189
  · decide +kernel
theorem w698PrimeP : w698P.Prime := w698BasePrime4871183
theorem w698PrimeQ : w698Q.Prime :=
  companion_pair_pocklington w698P 505 w698Q w698N 3 11223 w698PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w698Window : intervalExcluded (w698Q+1) w698U :=
  prime_power_adjacent_window_both w698Q 0 w698P 504 w698Q w698U 2 16
    w698PrimeQ w698PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w698Complete : intervalExcluded 2 w698U :=
  intervalExcluded_join _ _ _ _ w697Complete w698Window (by decide +kernel)
theorem gap_at_least_three_w698 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w698U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w698Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w698PrimeQ
#print axioms w698Window
#print axioms gap_at_least_three_w698
end Erdos287
