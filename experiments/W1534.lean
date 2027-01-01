module
public import W1533
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1534P : Nat := 28090147
def w1534H : Nat := w1534P^474
def w1534N : Nat := 2*w1534H
def w1534Q : Nat := w1534N-1
def w1534U : Nat := 13590*(w1534Q/5000)
private theorem w1534BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1534BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1534BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1534BasePrime668813 : Nat.Prime 668813 := by norm_num
private theorem w1534BasePrime28090147 : Nat.Prime 28090147 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(7,1),(668813,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1534BasePrime2 | exact w1534BasePrime3 | exact w1534BasePrime7 | exact w1534BasePrime668813
  · decide +kernel
theorem w1534PrimeP : w1534P.Prime := w1534BasePrime28090147
theorem w1534PrimeQ : w1534Q.Prime :=
  companion_pair_pocklington w1534P 474 w1534Q w1534N 3 11731 w1534PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1534Window : intervalExcluded (w1534Q+1) w1534U :=
  prime_power_adjacent_window_both w1534Q 0 w1534P 473 w1534Q w1534U 2 5
    w1534PrimeQ w1534PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1534Complete : intervalExcluded 2 w1534U :=
  intervalExcluded_join _ _ _ _ w1533Complete w1534Window (by decide +kernel)
theorem gap_at_least_three_w1534 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1534U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1534Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1534PrimeQ
#print axioms w1534Window
#print axioms gap_at_least_three_w1534
end Erdos287
