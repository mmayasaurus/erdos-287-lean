module
public import W551
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w552P : Nat := 1516313111003
def w552H : Nat := w552P^275
def w552N : Nat := 4*w552H
def w552Q : Nat := w552N-1
def w552U : Nat := 13590*(w552Q/5000)
private theorem w552BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w552BasePrime5749 : Nat.Prime 5749 := by norm_num
private theorem w552BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w552BasePrime336419 : Nat.Prime 336419 := by norm_num
private theorem w552BasePrime131876249 : Nat.Prime 131876249 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(7,2),(336419,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w552BasePrime2 | exact w552BasePrime7 | exact w552BasePrime336419
  · decide +kernel
private theorem w552BasePrime1516313111003 : Nat.Prime 1516313111003 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5749,1),(131876249,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w552BasePrime2 | exact w552BasePrime5749 | exact w552BasePrime131876249
  · decide +kernel
theorem w552PrimeP : w552P.Prime := w552BasePrime1516313111003
theorem w552PrimeQ : w552Q.Prime :=
  companion_pair_pocklington w552P 275 w552Q w552N 3 11131 w552PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w552Window : intervalExcluded (w552Q+1) w552U :=
  prime_power_adjacent_window_both w552Q 0 w552P 274 w552Q w552U 2 10
    w552PrimeQ w552PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w552Complete : intervalExcluded 2 w552U :=
  intervalExcluded_join _ _ _ _ w551Complete w552Window (by decide +kernel)
theorem gap_at_least_three_w552 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w552U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w552Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w552PrimeQ
#print axioms w552Window
#print axioms gap_at_least_three_w552
end Erdos287
