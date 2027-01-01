module
public import W1511
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1512P : Nat := 2124877719997
def w1512H : Nat := w1512P^286
def w1512N : Nat := 8*w1512H
def w1512Q : Nat := w1512N-1
def w1512U : Nat := 13590*(w1512Q/5000)
private theorem w1512BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1512BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1512BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1512BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w1512BasePrime241 : Nat.Prime 241 := by norm_num
private theorem w1512BasePrime57223 : Nat.Prime 57223 := by norm_num
private theorem w1512BasePrime55162973 : Nat.Prime 55162973 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(241,1),(57223,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1512BasePrime2 | exact w1512BasePrime241 | exact w1512BasePrime57223
  · decide +kernel
private theorem w1512BasePrime59024381111 : Nat.Prime 59024381111 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(107,1),(55162973,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1512BasePrime2 | exact w1512BasePrime5 | exact w1512BasePrime107 | exact w1512BasePrime55162973
  · decide +kernel
private theorem w1512BasePrime2124877719997 : Nat.Prime 2124877719997 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(59024381111,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1512BasePrime2 | exact w1512BasePrime3 | exact w1512BasePrime59024381111
  · decide +kernel
theorem w1512PrimeP : w1512P.Prime := w1512BasePrime2124877719997
theorem w1512PrimeQ : w1512Q.Prime :=
  companion_pair_pocklington w1512P 286 w1512Q w1512N 4 11716 w1512PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1512Window : intervalExcluded (w1512Q+1) w1512U :=
  prime_power_adjacent_window_both w1512Q 0 w1512P 285 w1512Q w1512U 2 21
    w1512PrimeQ w1512PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1512Complete : intervalExcluded 2 w1512U :=
  intervalExcluded_join _ _ _ _ w1511Complete w1512Window (by decide +kernel)
theorem gap_at_least_three_w1512 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1512U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1512Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1512PrimeQ
#print axioms w1512Window
#print axioms gap_at_least_three_w1512
end Erdos287
