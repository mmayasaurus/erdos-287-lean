module
public import W1726
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1727P : Nat := 60723754283
def w1727H : Nat := w1727P^331
def w1727N : Nat := 6*w1727H
def w1727Q : Nat := w1727N-1
def w1727U : Nat := 13590*(w1727Q/5000)
private theorem w1727BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1727BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1727BasePrime59357 : Nat.Prime 59357 := by norm_num
private theorem w1727BasePrime30089 : Nat.Prime 30089 := by norm_num
private theorem w1727BasePrime60723754283 : Nat.Prime 60723754283 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,1),(59357,1),(30089,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1727BasePrime2 | exact w1727BasePrime17 | exact w1727BasePrime59357 | exact w1727BasePrime30089
  · decide +kernel
theorem w1727PrimeP : w1727P.Prime := w1727BasePrime60723754283
theorem w1727PrimeQ : w1727Q.Prime :=
  companion_pair_pocklington w1727P 331 w1727Q w1727N 4 11861 w1727PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1727Window : intervalExcluded (w1727Q+1) w1727U :=
  prime_power_adjacent_window_both w1727Q 0 w1727P 330 w1727Q w1727U 2 16
    w1727PrimeQ w1727PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1727Complete : intervalExcluded 2 w1727U :=
  intervalExcluded_join _ _ _ _ w1726Complete w1727Window (by decide +kernel)
theorem gap_at_least_three_w1727 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1727U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1727Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1727PrimeQ
#print axioms w1727Window
#print axioms gap_at_least_three_w1727
end Erdos287
