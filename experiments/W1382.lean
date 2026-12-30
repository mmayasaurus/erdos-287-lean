module
public import W1381
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1382P : Nat := 186101521909
def w1382H : Nat := w1382P^311
def w1382N : Nat := 8*w1382H
def w1382Q : Nat := w1382N-1
def w1382U : Nat := 13590*(w1382Q/5000)
private theorem w1382BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1382BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1382BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w1382BasePrime5113 : Nat.Prime 5113 := by norm_num
private theorem w1382BasePrime27827 : Nat.Prime 27827 := by norm_num
private theorem w1382BasePrime186101521909 : Nat.Prime 186101521909 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(109,1),(5113,1),(27827,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1382BasePrime2 | exact w1382BasePrime3 | exact w1382BasePrime109 | exact w1382BasePrime5113 | exact w1382BasePrime27827
  · decide +kernel
theorem w1382PrimeP : w1382P.Prime := w1382BasePrime186101521909
theorem w1382PrimeQ : w1382Q.Prime :=
  companion_pair_pocklington w1382P 311 w1382Q w1382N 4 11647 w1382PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1382Window : intervalExcluded (w1382Q+1) w1382U :=
  prime_power_adjacent_window_both w1382Q 0 w1382P 310 w1382Q w1382U 2 21
    w1382PrimeQ w1382PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1382Complete : intervalExcluded 2 w1382U :=
  intervalExcluded_join _ _ _ _ w1381Complete w1382Window (by decide +kernel)
theorem gap_at_least_three_w1382 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1382U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1382Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1382PrimeQ
#print axioms w1382Window
#print axioms gap_at_least_three_w1382
end Erdos287
