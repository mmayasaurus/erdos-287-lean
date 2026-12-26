module
public import W728
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w729P : Nat := 34126727
def w729H : Nat := w729P^449
def w729N : Nat := 4*w729H
def w729Q : Nat := w729N-1
def w729U : Nat := 13590*(w729Q/5000)
private theorem w729BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w729BasePrime227 : Nat.Prime 227 := by norm_num
private theorem w729BasePrime75169 : Nat.Prime 75169 := by norm_num
private theorem w729BasePrime34126727 : Nat.Prime 34126727 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(227,1),(75169,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w729BasePrime2 | exact w729BasePrime227 | exact w729BasePrime75169
  · decide +kernel
theorem w729PrimeP : w729P.Prime := w729BasePrime34126727
theorem w729PrimeQ : w729Q.Prime :=
  companion_pair_pocklington w729P 449 w729Q w729N 3 11239 w729PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w729Window : intervalExcluded (w729Q+1) w729U :=
  prime_power_adjacent_window_both w729Q 0 w729P 448 w729Q w729U 2 10
    w729PrimeQ w729PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w729Complete : intervalExcluded 2 w729U :=
  intervalExcluded_join _ _ _ _ w728Complete w729Window (by decide +kernel)
theorem gap_at_least_three_w729 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w729U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w729Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w729PrimeQ
#print axioms w729Window
#print axioms gap_at_least_three_w729
end Erdos287
