module
public import W915
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w916P : Nat := 5471934133
def w916H : Nat := w916P^351
def w916N : Nat := 6*w916H
def w916Q : Nat := w916N-1
def w916U : Nat := 13590*(w916Q/5000)
private theorem w916BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w916BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w916BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w916BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w916BasePrime139 : Nat.Prime 139 := by norm_num
private theorem w916BasePrime283 : Nat.Prime 283 := by norm_num
private theorem w916BasePrime65142073 : Nat.Prime 65142073 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(23,1),(139,1),(283,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w916BasePrime2 | exact w916BasePrime3 | exact w916BasePrime23 | exact w916BasePrime139 | exact w916BasePrime283
  · decide +kernel
private theorem w916BasePrime5471934133 : Nat.Prime 5471934133 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(7,1),(65142073,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w916BasePrime2 | exact w916BasePrime3 | exact w916BasePrime7 | exact w916BasePrime65142073
  · decide +kernel
theorem w916PrimeP : w916P.Prime := w916BasePrime5471934133
theorem w916PrimeQ : w916Q.Prime :=
  companion_pair_pocklington w916P 351 w916Q w916N 4 11359 w916PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w916Window : intervalExcluded (w916Q+1) w916U :=
  prime_power_adjacent_window_both w916Q 0 w916P 350 w916Q w916U 2 16
    w916PrimeQ w916PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w916Complete : intervalExcluded 2 w916U :=
  intervalExcluded_join _ _ _ _ w915Complete w916Window (by decide +kernel)
theorem gap_at_least_three_w916 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w916U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w916Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w916PrimeQ
#print axioms w916Window
#print axioms gap_at_least_three_w916
end Erdos287
