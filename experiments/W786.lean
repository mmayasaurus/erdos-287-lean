module
public import W785
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w786P : Nat := 156901377043
def w786H : Nat := w786P^303
def w786N : Nat := 2*w786H
def w786Q : Nat := w786N-1
def w786U : Nat := 13590*(w786Q/5000)
private theorem w786BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w786BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w786BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w786BasePrime211 : Nat.Prime 211 := by norm_num
private theorem w786BasePrime677239 : Nat.Prime 677239 := by norm_num
private theorem w786BasePrime156901377043 : Nat.Prime 156901377043 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(61,1),(211,1),(677239,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w786BasePrime2 | exact w786BasePrime3 | exact w786BasePrime61 | exact w786BasePrime211 | exact w786BasePrime677239
  · decide +kernel
theorem w786PrimeP : w786P.Prime := w786BasePrime156901377043
theorem w786PrimeQ : w786Q.Prime :=
  companion_pair_pocklington w786P 303 w786Q w786N 3 11271 w786PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w786Window : intervalExcluded (w786Q+1) w786U :=
  prime_power_adjacent_window_both w786Q 0 w786P 302 w786Q w786U 2 5
    w786PrimeQ w786PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w786Complete : intervalExcluded 2 w786U :=
  intervalExcluded_join _ _ _ _ w785Complete w786Window (by decide +kernel)
theorem gap_at_least_three_w786 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w786U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w786Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w786PrimeQ
#print axioms w786Window
#print axioms gap_at_least_three_w786
end Erdos287
