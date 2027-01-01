module
public import W1664
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1665P : Nat := 21607111
def w1665H : Nat := w1665P^485
def w1665N : Nat := 2*w1665H
def w1665Q : Nat := w1665N-1
def w1665U : Nat := 13590*(w1665Q/5000)
private theorem w1665BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1665BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1665BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1665BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1665BasePrime34297 : Nat.Prime 34297 := by norm_num
private theorem w1665BasePrime21607111 : Nat.Prime 21607111 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=12) (factorization:=[(2,1),(3,2),(5,1),(7,1),(34297,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1665BasePrime2 | exact w1665BasePrime3 | exact w1665BasePrime5 | exact w1665BasePrime7 | exact w1665BasePrime34297
  · decide +kernel
theorem w1665PrimeP : w1665P.Prime := w1665BasePrime21607111
theorem w1665PrimeQ : w1665Q.Prime :=
  companion_pair_pocklington w1665P 485 w1665Q w1665N 6 11820 w1665PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1665Window : intervalExcluded (w1665Q+1) w1665U :=
  prime_power_adjacent_window_both w1665Q 0 w1665P 484 w1665Q w1665U 2 5
    w1665PrimeQ w1665PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1665Complete : intervalExcluded 2 w1665U :=
  intervalExcluded_join _ _ _ _ w1664Complete w1665Window (by decide +kernel)
theorem gap_at_least_three_w1665 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1665U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1665Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1665PrimeQ
#print axioms w1665Window
#print axioms gap_at_least_three_w1665
end Erdos287
