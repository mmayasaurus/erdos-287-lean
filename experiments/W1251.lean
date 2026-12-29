module
public import W1250
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1251P : Nat := 20011177859
def w1251H : Nat := w1251P^338
def w1251N : Nat := 2*w1251H
def w1251Q : Nat := w1251N-1
def w1251U : Nat := 13590*(w1251Q/5000)
private theorem w1251BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1251BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1251BasePrime7121 : Nat.Prime 7121 := by norm_num
private theorem w1251BasePrime100363 : Nat.Prime 100363 := by norm_num
private theorem w1251BasePrime1429369847 : Nat.Prime 1429369847 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7121,1),(100363,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1251BasePrime2 | exact w1251BasePrime7121 | exact w1251BasePrime100363
  · decide +kernel
private theorem w1251BasePrime20011177859 : Nat.Prime 20011177859 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(1429369847,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1251BasePrime2 | exact w1251BasePrime7 | exact w1251BasePrime1429369847
  · decide +kernel
theorem w1251PrimeP : w1251P.Prime := w1251BasePrime20011177859
theorem w1251PrimeQ : w1251Q.Prime :=
  companion_pair_pocklington w1251P 338 w1251Q w1251N 15 11569 w1251PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1251Window : intervalExcluded (w1251Q+1) w1251U :=
  prime_power_adjacent_window_both w1251Q 0 w1251P 337 w1251Q w1251U 2 5
    w1251PrimeQ w1251PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1251Complete : intervalExcluded 2 w1251U :=
  intervalExcluded_join _ _ _ _ w1250Complete w1251Window (by decide +kernel)
theorem gap_at_least_three_w1251 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1251U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1251Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1251PrimeQ
#print axioms w1251Window
#print axioms gap_at_least_three_w1251
end Erdos287
