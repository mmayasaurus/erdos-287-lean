module
public import W867
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w868P : Nat := 712769581
def w868H : Nat := w868P^385
def w868N : Nat := 2*w868H
def w868Q : Nat := w868N-1
def w868U : Nat := 13590*(w868Q/5000)
private theorem w868BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w868BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w868BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w868BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w868BasePrime40823 : Nat.Prime 40823 := by norm_num
private theorem w868BasePrime712769581 : Nat.Prime 712769581 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(5,1),(97,1),(40823,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w868BasePrime2 | exact w868BasePrime3 | exact w868BasePrime5 | exact w868BasePrime97 | exact w868BasePrime40823
  · decide +kernel
theorem w868PrimeP : w868P.Prime := w868BasePrime712769581
theorem w868PrimeQ : w868Q.Prime :=
  companion_pair_pocklington w868P 385 w868Q w868N 9 11325 w868PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w868Window : intervalExcluded (w868Q+1) w868U :=
  prime_power_adjacent_window_both w868Q 0 w868P 384 w868Q w868U 2 5
    w868PrimeQ w868PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w868Complete : intervalExcluded 2 w868U :=
  intervalExcluded_join _ _ _ _ w867Complete w868Window (by decide +kernel)
theorem gap_at_least_three_w868 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w868U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w868Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w868PrimeQ
#print axioms w868Window
#print axioms gap_at_least_three_w868
end Erdos287
