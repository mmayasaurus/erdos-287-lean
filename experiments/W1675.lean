module
public import W1674
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1675P : Nat := 31042159
def w1675H : Nat := w1675P^475
def w1675N : Nat := 2*w1675H
def w1675Q : Nat := w1675N-1
def w1675U : Nat := 13590*(w1675Q/5000)
private theorem w1675BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1675BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1675BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1675BasePrime739099 : Nat.Prime 739099 := by norm_num
private theorem w1675BasePrime31042159 : Nat.Prime 31042159 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(7,1),(739099,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1675BasePrime2 | exact w1675BasePrime3 | exact w1675BasePrime7 | exact w1675BasePrime739099
  · decide +kernel
theorem w1675PrimeP : w1675P.Prime := w1675BasePrime31042159
theorem w1675PrimeQ : w1675Q.Prime :=
  companion_pair_pocklington w1675P 475 w1675Q w1675N 3 11824 w1675PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1675Window : intervalExcluded (w1675Q+1) w1675U :=
  prime_power_adjacent_window_both w1675Q 0 w1675P 474 w1675Q w1675U 2 5
    w1675PrimeQ w1675PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1675Complete : intervalExcluded 2 w1675U :=
  intervalExcluded_join _ _ _ _ w1674Complete w1675Window (by decide +kernel)
theorem gap_at_least_three_w1675 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1675U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1675Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1675PrimeQ
#print axioms w1675Window
#print axioms gap_at_least_three_w1675
end Erdos287
