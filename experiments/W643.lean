module
public import W642
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w643P : Nat := 587327399
def w643H : Nat := w643P^384
def w643N : Nat := 2*w643H
def w643Q : Nat := w643N-1
def w643U : Nat := 13590*(w643Q/5000)
private theorem w643BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w643BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w643BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w643BasePrime687737 : Nat.Prime 687737 := by norm_num
private theorem w643BasePrime587327399 : Nat.Prime 587327399 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(7,1),(61,1),(687737,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w643BasePrime2 | exact w643BasePrime7 | exact w643BasePrime61 | exact w643BasePrime687737
  · decide +kernel
theorem w643PrimeP : w643P.Prime := w643BasePrime587327399
theorem w643PrimeQ : w643Q.Prime :=
  companion_pair_pocklington w643P 384 w643Q w643N 21 11188 w643PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w643Window : intervalExcluded (w643Q+1) w643U :=
  prime_power_adjacent_window_both w643Q 0 w643P 383 w643Q w643U 2 5
    w643PrimeQ w643PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w643Complete : intervalExcluded 2 w643U :=
  intervalExcluded_join _ _ _ _ w642Complete w643Window (by decide +kernel)
theorem gap_at_least_three_w643 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w643U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w643Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w643PrimeQ
#print axioms w643Window
#print axioms gap_at_least_three_w643
end Erdos287
