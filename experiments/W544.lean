module
public import W543
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w544P : Nat := 45899767
def w544H : Nat := w544P^437
def w544N : Nat := 2*w544H
def w544Q : Nat := w544N-1
def w544U : Nat := 13590*(w544Q/5000)
private theorem w544BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w544BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w544BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w544BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w544BasePrime10079 : Nat.Prime 10079 := by norm_num
private theorem w544BasePrime45899767 : Nat.Prime 45899767 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(11,1),(23,1),(10079,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w544BasePrime2 | exact w544BasePrime3 | exact w544BasePrime11 | exact w544BasePrime23 | exact w544BasePrime10079
  · decide +kernel
theorem w544PrimeP : w544P.Prime := w544BasePrime45899767
theorem w544PrimeQ : w544Q.Prime :=
  companion_pair_pocklington w544P 437 w544Q w544N 3 11125 w544PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w544Window : intervalExcluded (w544Q+1) w544U :=
  prime_power_adjacent_window_both w544Q 0 w544P 436 w544Q w544U 2 5
    w544PrimeQ w544PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w544Complete : intervalExcluded 2 w544U :=
  intervalExcluded_join _ _ _ _ w543Complete w544Window (by decide +kernel)
theorem gap_at_least_three_w544 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w544U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w544Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w544PrimeQ
#print axioms w544Window
#print axioms gap_at_least_three_w544
end Erdos287
