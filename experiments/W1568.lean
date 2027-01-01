module
public import W1567
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1568P : Nat := 17981693111
def w1568H : Nat := w1568P^345
def w1568N : Nat := 4*w1568H
def w1568Q : Nat := w1568N-1
def w1568U : Nat := 13590*(w1568Q/5000)
private theorem w1568BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1568BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1568BasePrime197 : Nat.Prime 197 := by norm_num
private theorem w1568BasePrime1867 : Nat.Prime 1867 := by norm_num
private theorem w1568BasePrime4889 : Nat.Prime 4889 := by norm_num
private theorem w1568BasePrime17981693111 : Nat.Prime 17981693111 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(197,1),(1867,1),(4889,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1568BasePrime2 | exact w1568BasePrime5 | exact w1568BasePrime197 | exact w1568BasePrime1867 | exact w1568BasePrime4889
  · decide +kernel
theorem w1568PrimeP : w1568P.Prime := w1568BasePrime17981693111
theorem w1568PrimeQ : w1568Q.Prime :=
  companion_pair_pocklington w1568P 345 w1568Q w1568N 3 11756 w1568PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1568Window : intervalExcluded (w1568Q+1) w1568U :=
  prime_power_adjacent_window_both w1568Q 0 w1568P 344 w1568Q w1568U 2 10
    w1568PrimeQ w1568PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1568Complete : intervalExcluded 2 w1568U :=
  intervalExcluded_join _ _ _ _ w1567Complete w1568Window (by decide +kernel)
theorem gap_at_least_three_w1568 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1568U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1568Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1568PrimeQ
#print axioms w1568Window
#print axioms gap_at_least_three_w1568
end Erdos287
