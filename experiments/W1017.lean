module
public import W1016
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1017P : Nat := 655152599131
def w1017H : Nat := w1017P^291
def w1017N : Nat := 2*w1017H
def w1017Q : Nat := w1017N-1
def w1017U : Nat := 13590*(w1017Q/5000)
private theorem w1017BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1017BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1017BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1017BasePrime691 : Nat.Prime 691 := by norm_num
private theorem w1017BasePrime2389 : Nat.Prime 2389 := by norm_num
private theorem w1017BasePrime13229 : Nat.Prime 13229 := by norm_num
private theorem w1017BasePrime655152599131 : Nat.Prime 655152599131 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(691,1),(2389,1),(13229,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1017BasePrime2 | exact w1017BasePrime3 | exact w1017BasePrime5 | exact w1017BasePrime691 | exact w1017BasePrime2389 | exact w1017BasePrime13229
  · decide +kernel
theorem w1017PrimeP : w1017P.Prime := w1017BasePrime655152599131
theorem w1017PrimeQ : w1017Q.Prime :=
  companion_pair_pocklington w1017P 291 w1017Q w1017N 6 11425 w1017PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1017Window : intervalExcluded (w1017Q+1) w1017U :=
  prime_power_adjacent_window_both w1017Q 0 w1017P 290 w1017Q w1017U 2 5
    w1017PrimeQ w1017PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1017Complete : intervalExcluded 2 w1017U :=
  intervalExcluded_join _ _ _ _ w1016Complete w1017Window (by decide +kernel)
theorem gap_at_least_three_w1017 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1017U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1017Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1017PrimeQ
#print axioms w1017Window
#print axioms gap_at_least_three_w1017
end Erdos287
