module
public import W1108
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1109P : Nat := 53645550611
def w1109H : Nat := w1109P^322
def w1109N : Nat := 8*w1109H
def w1109Q : Nat := w1109N-1
def w1109U : Nat := 13590*(w1109Q/5000)
private theorem w1109BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1109BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1109BasePrime28687 : Nat.Prime 28687 := by norm_num
private theorem w1109BasePrime187003 : Nat.Prime 187003 := by norm_num
private theorem w1109BasePrime53645550611 : Nat.Prime 53645550611 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(28687,1),(187003,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1109BasePrime2 | exact w1109BasePrime5 | exact w1109BasePrime28687 | exact w1109BasePrime187003
  · decide +kernel
theorem w1109PrimeP : w1109P.Prime := w1109BasePrime53645550611
theorem w1109PrimeQ : w1109Q.Prime :=
  companion_pair_pocklington w1109P 322 w1109Q w1109N 3 11481 w1109PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1109Window : intervalExcluded (w1109Q+1) w1109U :=
  prime_power_adjacent_window_both w1109Q 0 w1109P 321 w1109Q w1109U 2 21
    w1109PrimeQ w1109PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1109Complete : intervalExcluded 2 w1109U :=
  intervalExcluded_join _ _ _ _ w1108Complete w1109Window (by decide +kernel)
theorem gap_at_least_three_w1109 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1109U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1109Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1109PrimeQ
#print axioms w1109Window
#print axioms gap_at_least_three_w1109
end Erdos287
