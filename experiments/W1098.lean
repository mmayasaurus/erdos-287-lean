module
public import W1097
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1098P : Nat := 49117703
def w1098H : Nat := w1098P^449
def w1098N : Nat := 6*w1098H
def w1098Q : Nat := w1098N-1
def w1098U : Nat := 13590*(w1098Q/5000)
private theorem w1098BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1098BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1098BasePrime577 : Nat.Prime 577 := by norm_num
private theorem w1098BasePrime1373 : Nat.Prime 1373 := by norm_num
private theorem w1098BasePrime49117703 : Nat.Prime 49117703 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(31,1),(577,1),(1373,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1098BasePrime2 | exact w1098BasePrime31 | exact w1098BasePrime577 | exact w1098BasePrime1373
  · decide +kernel
theorem w1098PrimeP : w1098P.Prime := w1098BasePrime49117703
theorem w1098PrimeQ : w1098Q.Prime :=
  companion_pair_pocklington w1098P 449 w1098Q w1098N 3 11476 w1098PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1098Window : intervalExcluded (w1098Q+1) w1098U :=
  prime_power_adjacent_window_both w1098Q 0 w1098P 448 w1098Q w1098U 2 16
    w1098PrimeQ w1098PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1098Complete : intervalExcluded 2 w1098U :=
  intervalExcluded_join _ _ _ _ w1097Complete w1098Window (by decide +kernel)
theorem gap_at_least_three_w1098 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1098U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1098Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1098PrimeQ
#print axioms w1098Window
#print axioms gap_at_least_three_w1098
end Erdos287
