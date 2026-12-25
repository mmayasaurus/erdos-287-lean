module
public import W352
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w353P : Nat := 1439782261
def w353H : Nat := w353P^362
def w353N : Nat := 2*w353H
def w353Q : Nat := w353N-1
def w353U : Nat := 13590*(w353Q/5000)
private theorem w353BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w353BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w353BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w353BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w353BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w353BasePrime21031 : Nat.Prime 21031 := by norm_num
private theorem w353BasePrime1439782261 : Nat.Prime 1439782261 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(5,1),(7,1),(163,1),(21031,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w353BasePrime2 | exact w353BasePrime3 | exact w353BasePrime5 | exact w353BasePrime7 | exact w353BasePrime163 | exact w353BasePrime21031
  · decide +kernel
theorem w353PrimeP : w353P.Prime := w353BasePrime1439782261
theorem w353PrimeQ : w353Q.Prime :=
  companion_pair_pocklington w353P 362 w353Q w353N 21 11016 w353PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w353Window : intervalExcluded (w353Q+1) w353U :=
  prime_power_adjacent_window_both w353Q 0 w353P 361 w353Q w353U 2 5
    w353PrimeQ w353PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w353Complete : intervalExcluded 2 w353U :=
  intervalExcluded_join _ _ _ _ w352Complete w353Window (by decide +kernel)
theorem gap_at_least_three_w353 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w353U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w353Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w353PrimeQ
#print axioms w353Window
#print axioms gap_at_least_three_w353
end Erdos287
