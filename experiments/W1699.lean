module
public import W1698
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1699P : Nat := 62800795219
def w1699H : Nat := w1699P^330
def w1699N : Nat := 2*w1699H
def w1699Q : Nat := w1699N-1
def w1699U : Nat := 13590*(w1699Q/5000)
private theorem w1699BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1699BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1699BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1699BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1699BasePrime263 : Nat.Prime 263 := by norm_num
private theorem w1699BasePrime5563 : Nat.Prime 5563 := by norm_num
private theorem w1699BasePrime2926139 : Nat.Prime 2926139 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(263,1),(5563,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1699BasePrime2 | exact w1699BasePrime263 | exact w1699BasePrime5563
  · decide +kernel
private theorem w1699BasePrime62800795219 : Nat.Prime 62800795219 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=12) (factorization:=[(2,1),(3,1),(7,2),(73,1),(2926139,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1699BasePrime2 | exact w1699BasePrime3 | exact w1699BasePrime7 | exact w1699BasePrime73 | exact w1699BasePrime2926139
  · decide +kernel
theorem w1699PrimeP : w1699P.Prime := w1699BasePrime62800795219
theorem w1699PrimeQ : w1699Q.Prime :=
  companion_pair_pocklington w1699P 330 w1699Q w1699N 15 11840 w1699PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1699Window : intervalExcluded (w1699Q+1) w1699U :=
  prime_power_adjacent_window_both w1699Q 0 w1699P 329 w1699Q w1699U 2 5
    w1699PrimeQ w1699PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1699Complete : intervalExcluded 2 w1699U :=
  intervalExcluded_join _ _ _ _ w1698Complete w1699Window (by decide +kernel)
theorem gap_at_least_three_w1699 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1699U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1699Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1699PrimeQ
#print axioms w1699Window
#print axioms gap_at_least_three_w1699
end Erdos287
