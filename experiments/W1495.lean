module
public import W1494
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1495P : Nat := 8953581824851
def w1495H : Nat := w1495P^272
def w1495N : Nat := 2*w1495H
def w1495Q : Nat := w1495N-1
def w1495U : Nat := 13590*(w1495Q/5000)
private theorem w1495BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1495BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1495BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1495BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1495BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1495BasePrime1051 : Nat.Prime 1051 := by norm_num
private theorem w1495BasePrime74047 : Nat.Prime 74047 := by norm_num
private theorem w1495BasePrime8953581824851 : Nat.Prime 8953581824851 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(3,1),(5,2),(13,1),(59,1),(1051,1),(74047,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1495BasePrime2 | exact w1495BasePrime3 | exact w1495BasePrime5 | exact w1495BasePrime13 | exact w1495BasePrime59 | exact w1495BasePrime1051 | exact w1495BasePrime74047
  · decide +kernel
theorem w1495PrimeP : w1495P.Prime := w1495BasePrime8953581824851
theorem w1495PrimeQ : w1495Q.Prime :=
  companion_pair_pocklington w1495P 272 w1495Q w1495N 17 11705 w1495PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1495Window : intervalExcluded (w1495Q+1) w1495U :=
  prime_power_adjacent_window_both w1495Q 0 w1495P 271 w1495Q w1495U 2 5
    w1495PrimeQ w1495PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1495Complete : intervalExcluded 2 w1495U :=
  intervalExcluded_join _ _ _ _ w1494Complete w1495Window (by decide +kernel)
theorem gap_at_least_three_w1495 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1495U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1495Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1495PrimeQ
#print axioms w1495Window
#print axioms gap_at_least_three_w1495
end Erdos287
