module
public import W1742
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1743P : Nat := 55982809
def w1743H : Nat := w1743P^461
def w1743N : Nat := 6*w1743H
def w1743Q : Nat := w1743N-1
def w1743U : Nat := 13590*(w1743Q/5000)
private theorem w1743BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1743BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1743BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1743BasePrime277 : Nat.Prime 277 := by norm_num
private theorem w1743BasePrime401 : Nat.Prime 401 := by norm_num
private theorem w1743BasePrime55982809 : Nat.Prime 55982809 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=19) (factorization:=[(2,3),(3,2),(7,1),(277,1),(401,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1743BasePrime2 | exact w1743BasePrime3 | exact w1743BasePrime7 | exact w1743BasePrime277 | exact w1743BasePrime401
  · decide +kernel
theorem w1743PrimeP : w1743P.Prime := w1743BasePrime55982809
theorem w1743PrimeQ : w1743Q.Prime :=
  companion_pair_pocklington w1743P 461 w1743Q w1743N 3 11870 w1743PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1743Window : intervalExcluded (w1743Q+1) w1743U :=
  prime_power_adjacent_window_both w1743Q 0 w1743P 460 w1743Q w1743U 2 16
    w1743PrimeQ w1743PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1743Complete : intervalExcluded 2 w1743U :=
  intervalExcluded_join _ _ _ _ w1742Complete w1743Window (by decide +kernel)
theorem gap_at_least_three_w1743 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1743U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1743Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1743PrimeQ
#print axioms w1743Window
#print axioms gap_at_least_three_w1743
end Erdos287
