module
public import W726
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w727P : Nat := 2613829
def w727H : Nat := w727P^527
def w727N : Nat := 6*w727H
def w727Q : Nat := w727N-1
def w727U : Nat := 13590*(w727Q/5000)
private theorem w727BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w727BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w727BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w727BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w727BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w727BasePrime2613829 : Nat.Prime 2613829 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(7,1),(29,2),(37,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w727BasePrime2 | exact w727BasePrime3 | exact w727BasePrime7 | exact w727BasePrime29 | exact w727BasePrime37
  · decide +kernel
theorem w727PrimeP : w727P.Prime := w727BasePrime2613829
theorem w727PrimeQ : w727Q.Prime :=
  companion_pair_pocklington w727P 527 w727Q w727N 3 11239 w727PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w727Window : intervalExcluded (w727Q+1) w727U :=
  prime_power_adjacent_window_both w727Q 0 w727P 526 w727Q w727U 2 16
    w727PrimeQ w727PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w727Complete : intervalExcluded 2 w727U :=
  intervalExcluded_join _ _ _ _ w726Complete w727Window (by decide +kernel)
theorem gap_at_least_three_w727 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w727U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w727Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w727PrimeQ
#print axioms w727Window
#print axioms gap_at_least_three_w727
end Erdos287
