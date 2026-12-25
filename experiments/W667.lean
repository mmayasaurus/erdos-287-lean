module
public import W666
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w667P : Nat := 311563621
def w667H : Nat := w667P^397
def w667N : Nat := 2*w667H
def w667Q : Nat := w667N-1
def w667U : Nat := 13590*(w667Q/5000)
private theorem w667BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w667BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w667BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w667BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w667BasePrime24379 : Nat.Prime 24379 := by norm_num
private theorem w667BasePrime311563621 : Nat.Prime 311563621 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(5,1),(71,1),(24379,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w667BasePrime2 | exact w667BasePrime3 | exact w667BasePrime5 | exact w667BasePrime71 | exact w667BasePrime24379
  · decide +kernel
theorem w667PrimeP : w667P.Prime := w667BasePrime311563621
theorem w667PrimeQ : w667Q.Prime :=
  companion_pair_pocklington w667P 397 w667Q w667N 21 11204 w667PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w667Window : intervalExcluded (w667Q+1) w667U :=
  prime_power_adjacent_window_both w667Q 0 w667P 396 w667Q w667U 2 5
    w667PrimeQ w667PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w667Complete : intervalExcluded 2 w667U :=
  intervalExcluded_join _ _ _ _ w666Complete w667Window (by decide +kernel)
theorem gap_at_least_three_w667 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w667U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w667Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w667PrimeQ
#print axioms w667Window
#print axioms gap_at_least_three_w667
end Erdos287
