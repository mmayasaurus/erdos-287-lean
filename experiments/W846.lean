module
public import W845
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w846P : Nat := 6824417
def w846H : Nat := w846P^498
def w846N : Nat := 6*w846H
def w846Q : Nat := w846N-1
def w846U : Nat := 13590*(w846Q/5000)
private theorem w846BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w846BasePrime213263 : Nat.Prime 213263 := by norm_num
private theorem w846BasePrime6824417 : Nat.Prime 6824417 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(213263,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w846BasePrime2 | exact w846BasePrime213263
  · decide +kernel
theorem w846PrimeP : w846P.Prime := w846BasePrime6824417
theorem w846PrimeQ : w846Q.Prime :=
  companion_pair_pocklington w846P 498 w846Q w846N 3 11310 w846PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w846Window : intervalExcluded (w846Q+1) w846U :=
  prime_power_adjacent_window_both w846Q 0 w846P 497 w846Q w846U 2 16
    w846PrimeQ w846PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w846Complete : intervalExcluded 2 w846U :=
  intervalExcluded_join _ _ _ _ w845Complete w846Window (by decide +kernel)
theorem gap_at_least_three_w846 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w846U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w846Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w846PrimeQ
#print axioms w846Window
#print axioms gap_at_least_three_w846
end Erdos287
