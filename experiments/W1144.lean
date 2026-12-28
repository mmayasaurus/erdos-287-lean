module
public import W1143
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1144P : Nat := 40773353
def w1144H : Nat := w1144P^455
def w1144N : Nat := 6*w1144H
def w1144Q : Nat := w1144N-1
def w1144U : Nat := 13590*(w1144Q/5000)
private theorem w1144BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1144BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1144BasePrime124309 : Nat.Prime 124309 := by norm_num
private theorem w1144BasePrime40773353 : Nat.Prime 40773353 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(41,1),(124309,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1144BasePrime2 | exact w1144BasePrime41 | exact w1144BasePrime124309
  · decide +kernel
theorem w1144PrimeP : w1144P.Prime := w1144BasePrime40773353
theorem w1144PrimeQ : w1144Q.Prime :=
  companion_pair_pocklington w1144P 455 w1144Q w1144N 4 11507 w1144PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1144Window : intervalExcluded (w1144Q+1) w1144U :=
  prime_power_adjacent_window_both w1144Q 0 w1144P 454 w1144Q w1144U 2 16
    w1144PrimeQ w1144PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1144Complete : intervalExcluded 2 w1144U :=
  intervalExcluded_join _ _ _ _ w1143Complete w1144Window (by decide +kernel)
theorem gap_at_least_three_w1144 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1144U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1144Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1144PrimeQ
#print axioms w1144Window
#print axioms gap_at_least_three_w1144
end Erdos287
