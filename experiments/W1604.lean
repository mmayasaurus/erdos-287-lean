module
public import W1603
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1604P : Nat := 10339067087
def w1604H : Nat := w1604P^354
def w1604N : Nat := 2*w1604H
def w1604Q : Nat := w1604N-1
def w1604U : Nat := 13590*(w1604Q/5000)
private theorem w1604BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1604BasePrime11941 : Nat.Prime 11941 := by norm_num
private theorem w1604BasePrime432923 : Nat.Prime 432923 := by norm_num
private theorem w1604BasePrime10339067087 : Nat.Prime 10339067087 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11941,1),(432923,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1604BasePrime2 | exact w1604BasePrime11941 | exact w1604BasePrime432923
  · decide +kernel
theorem w1604PrimeP : w1604P.Prime := w1604BasePrime10339067087
theorem w1604PrimeQ : w1604Q.Prime :=
  companion_pair_pocklington w1604P 354 w1604Q w1604N 3 11779 w1604PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1604Window : intervalExcluded (w1604Q+1) w1604U :=
  prime_power_adjacent_window_both w1604Q 0 w1604P 353 w1604Q w1604U 2 5
    w1604PrimeQ w1604PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1604Complete : intervalExcluded 2 w1604U :=
  intervalExcluded_join _ _ _ _ w1603Complete w1604Window (by decide +kernel)
theorem gap_at_least_three_w1604 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1604U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1604Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1604PrimeQ
#print axioms w1604Window
#print axioms gap_at_least_three_w1604
end Erdos287
