module
public import W1032
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1033P : Nat := 41836819729
def w1033H : Nat := w1033P^324
def w1033N : Nat := 2*w1033H
def w1033Q : Nat := w1033N-1
def w1033U : Nat := 13590*(w1033Q/5000)
private theorem w1033BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1033BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1033BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1033BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1033BasePrime367 : Nat.Prime 367 := by norm_num
private theorem w1033BasePrime5021 : Nat.Prime 5021 := by norm_num
private theorem w1033BasePrime41836819729 : Nat.Prime 41836819729 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,4),(3,1),(11,1),(43,1),(367,1),(5021,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1033BasePrime2 | exact w1033BasePrime3 | exact w1033BasePrime11 | exact w1033BasePrime43 | exact w1033BasePrime367 | exact w1033BasePrime5021
  · decide +kernel
theorem w1033PrimeP : w1033P.Prime := w1033BasePrime41836819729
theorem w1033PrimeQ : w1033Q.Prime :=
  companion_pair_pocklington w1033P 324 w1033Q w1033N 51 11435 w1033PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1033Window : intervalExcluded (w1033Q+1) w1033U :=
  prime_power_adjacent_window_both w1033Q 0 w1033P 323 w1033Q w1033U 2 5
    w1033PrimeQ w1033PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1033Complete : intervalExcluded 2 w1033U :=
  intervalExcluded_join _ _ _ _ w1032Complete w1033Window (by decide +kernel)
theorem gap_at_least_three_w1033 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1033U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1033Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1033PrimeQ
#print axioms w1033Window
#print axioms gap_at_least_three_w1033
end Erdos287
