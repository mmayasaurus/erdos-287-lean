module
public import W1774
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1775P : Nat := 27151122241
def w1775H : Nat := w1775P^343
def w1775N : Nat := 2*w1775H
def w1775Q : Nat := w1775N-1
def w1775U : Nat := 13590*(w1775Q/5000)
private theorem w1775BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1775BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1775BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1775BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1775BasePrime787 : Nat.Prime 787 := by norm_num
private theorem w1775BasePrime27151122241 : Nat.Prime 27151122241 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,6),(3,4),(5,1),(11,3),(787,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1775BasePrime2 | exact w1775BasePrime3 | exact w1775BasePrime5 | exact w1775BasePrime11 | exact w1775BasePrime787
  · decide +kernel
theorem w1775PrimeP : w1775P.Prime := w1775BasePrime27151122241
theorem w1775PrimeQ : w1775Q.Prime :=
  companion_pair_pocklington w1775P 343 w1775Q w1775N 17 11891 w1775PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1775Window : intervalExcluded (w1775Q+1) w1775U :=
  prime_power_adjacent_window_both w1775Q 0 w1775P 342 w1775Q w1775U 2 5
    w1775PrimeQ w1775PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1775Complete : intervalExcluded 2 w1775U :=
  intervalExcluded_join _ _ _ _ w1774Complete w1775Window (by decide +kernel)
theorem gap_at_least_three_w1775 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1775U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1775Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1775PrimeQ
#print axioms w1775Window
#print axioms gap_at_least_three_w1775
end Erdos287
