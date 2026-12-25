module
public import W659
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w660P : Nat := 26668493
def w660H : Nat := w660P^454
def w660N : Nat := 2*w660H
def w660Q : Nat := w660N-1
def w660U : Nat := 13590*(w660Q/5000)
private theorem w660BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w660BasePrime823 : Nat.Prime 823 := by norm_num
private theorem w660BasePrime8101 : Nat.Prime 8101 := by norm_num
private theorem w660BasePrime26668493 : Nat.Prime 26668493 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(823,1),(8101,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w660BasePrime2 | exact w660BasePrime823 | exact w660BasePrime8101
  · decide +kernel
theorem w660PrimeP : w660P.Prime := w660BasePrime26668493
theorem w660PrimeQ : w660Q.Prime :=
  companion_pair_pocklington w660P 454 w660Q w660N 3 11202 w660PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w660Window : intervalExcluded (w660Q+1) w660U :=
  prime_power_adjacent_window_both w660Q 0 w660P 453 w660Q w660U 2 5
    w660PrimeQ w660PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w660Complete : intervalExcluded 2 w660U :=
  intervalExcluded_join _ _ _ _ w659Complete w660Window (by decide +kernel)
theorem gap_at_least_three_w660 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w660U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w660Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w660PrimeQ
#print axioms w660Window
#print axioms gap_at_least_three_w660
end Erdos287
