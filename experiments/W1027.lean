module
public import W1026
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1027P : Nat := 76858889563
def w1027H : Nat := w1027P^316
def w1027N : Nat := 2*w1027H
def w1027Q : Nat := w1027N-1
def w1027U : Nat := 13590*(w1027Q/5000)
private theorem w1027BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1027BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1027BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1027BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1027BasePrime1163 : Nat.Prime 1163 := by norm_num
private theorem w1027BasePrime20173 : Nat.Prime 20173 := by norm_num
private theorem w1027BasePrime46922399 : Nat.Prime 46922399 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=37) (factorization:=[(2,1),(1163,1),(20173,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1027BasePrime2 | exact w1027BasePrime1163 | exact w1027BasePrime20173
  · decide +kernel
private theorem w1027BasePrime76858889563 : Nat.Prime 76858889563 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(7,1),(13,1),(46922399,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1027BasePrime2 | exact w1027BasePrime3 | exact w1027BasePrime7 | exact w1027BasePrime13 | exact w1027BasePrime46922399
  · decide +kernel
theorem w1027PrimeP : w1027P.Prime := w1027BasePrime76858889563
theorem w1027PrimeQ : w1027Q.Prime :=
  companion_pair_pocklington w1027P 316 w1027Q w1027N 17 11430 w1027PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1027Window : intervalExcluded (w1027Q+1) w1027U :=
  prime_power_adjacent_window_both w1027Q 0 w1027P 315 w1027Q w1027U 2 5
    w1027PrimeQ w1027PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1027Complete : intervalExcluded 2 w1027U :=
  intervalExcluded_join _ _ _ _ w1026Complete w1027Window (by decide +kernel)
theorem gap_at_least_three_w1027 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1027U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1027Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1027PrimeQ
#print axioms w1027Window
#print axioms gap_at_least_three_w1027
end Erdos287
