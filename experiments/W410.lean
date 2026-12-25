module
public import W409
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w410P : Nat := 593462323
def w410H : Nat := w410P^379
def w410N : Nat := 2*w410H
def w410Q : Nat := w410N-1
def w410U : Nat := 13590*(w410Q/5000)
private theorem w410BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w410BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w410BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w410BasePrime378967 : Nat.Prime 378967 := by norm_num
private theorem w410BasePrime593462323 : Nat.Prime 593462323 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(29,1),(378967,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w410BasePrime2 | exact w410BasePrime3 | exact w410BasePrime29 | exact w410BasePrime378967
  · decide +kernel
theorem w410PrimeP : w410P.Prime := w410BasePrime593462323
theorem w410PrimeQ : w410Q.Prime :=
  companion_pair_pocklington w410P 379 w410Q w410N 3 11048 w410PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w410Window : intervalExcluded (w410Q+1) w410U :=
  prime_power_adjacent_window_both w410Q 0 w410P 378 w410Q w410U 2 5
    w410PrimeQ w410PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w410Complete : intervalExcluded 2 w410U :=
  intervalExcluded_join _ _ _ _ w409Complete w410Window (by decide +kernel)
theorem gap_at_least_three_w410 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w410U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w410Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w410PrimeQ
#print axioms w410Window
#print axioms gap_at_least_three_w410
end Erdos287
