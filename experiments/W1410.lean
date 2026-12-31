module
public import W1409
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1410P : Nat := 1555598801
def w1410H : Nat := w1410P^382
def w1410N : Nat := 2*w1410H
def w1410Q : Nat := w1410N-1
def w1410U : Nat := 13590*(w1410Q/5000)
private theorem w1410BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1410BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1410BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1410BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w1410BasePrime4241 : Nat.Prime 4241 := by norm_num
private theorem w1410BasePrime1555598801 : Nat.Prime 1555598801 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,2),(7,1),(131,1),(4241,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1410BasePrime2 | exact w1410BasePrime5 | exact w1410BasePrime7 | exact w1410BasePrime131 | exact w1410BasePrime4241
  · decide +kernel
theorem w1410PrimeP : w1410P.Prime := w1410BasePrime1555598801
theorem w1410PrimeQ : w1410Q.Prime :=
  companion_pair_pocklington w1410P 382 w1410Q w1410N 9 11667 w1410PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1410Window : intervalExcluded (w1410Q+1) w1410U :=
  prime_power_adjacent_window_both w1410Q 0 w1410P 381 w1410Q w1410U 2 5
    w1410PrimeQ w1410PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1410Complete : intervalExcluded 2 w1410U :=
  intervalExcluded_join _ _ _ _ w1409Complete w1410Window (by decide +kernel)
theorem gap_at_least_three_w1410 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1410U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1410Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1410PrimeQ
#print axioms w1410Window
#print axioms gap_at_least_three_w1410
end Erdos287
