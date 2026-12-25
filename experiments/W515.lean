module
public import W514
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w515P : Nat := 64433219
def w515H : Nat := w515P^428
def w515N : Nat := 2*w515H
def w515Q : Nat := w515N-1
def w515U : Nat := 13590*(w515Q/5000)
private theorem w515BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w515BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w515BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w515BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w515BasePrime24223 : Nat.Prime 24223 := by norm_num
private theorem w515BasePrime1695611 : Nat.Prime 1695611 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(7,1),(24223,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w515BasePrime2 | exact w515BasePrime5 | exact w515BasePrime7 | exact w515BasePrime24223
  · decide +kernel
private theorem w515BasePrime64433219 : Nat.Prime 64433219 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(19,1),(1695611,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w515BasePrime2 | exact w515BasePrime19 | exact w515BasePrime1695611
  · decide +kernel
theorem w515PrimeP : w515P.Prime := w515BasePrime64433219
theorem w515PrimeQ : w515Q.Prime :=
  companion_pair_pocklington w515P 428 w515Q w515N 5 11105 w515PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w515Window : intervalExcluded (w515Q+1) w515U :=
  prime_power_adjacent_window_both w515Q 0 w515P 427 w515Q w515U 2 5
    w515PrimeQ w515PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w515Complete : intervalExcluded 2 w515U :=
  intervalExcluded_join _ _ _ _ w514Complete w515Window (by decide +kernel)
theorem gap_at_least_three_w515 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w515U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w515Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w515PrimeQ
#print axioms w515Window
#print axioms gap_at_least_three_w515
end Erdos287
