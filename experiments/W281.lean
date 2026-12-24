module
public import W280
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w281P : Nat := 1311233479
def w281H : Nat := w281P^362
def w281N : Nat := 6*w281H
def w281Q : Nat := w281N+1
def w281U : Nat := 13590*(w281N/5000)
private theorem w281BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w281BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w281BasePrime503 : Nat.Prime 503 := by norm_num
private theorem w281BasePrime434471 : Nat.Prime 434471 := by norm_num
private theorem w281BasePrime1311233479 : Nat.Prime 1311233479 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(503,1),(434471,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w281BasePrime2 | exact w281BasePrime3 | exact w281BasePrime503 | exact w281BasePrime434471
  · decide +kernel
theorem w281PrimeP : w281P.Prime := w281BasePrime1311233479
theorem w281PrimeQ : w281Q.Prime :=
  prime_power_pocklington_fast w281P 362 w281Q 2 w281PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w281Window : intervalExcluded (w281N+1) w281U :=
  prime_power_adjacent_window w281P 361 w281Q w281N w281U 16 2
    w281PrimeP w281PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w281Complete : intervalExcluded 2 w281U :=
  intervalExcluded_join _ _ _ _ w280Complete w281Window (by decide +kernel)
theorem gap_at_least_three_w281 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w281U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w281Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w281PrimeQ
#print axioms w281Window
#print axioms gap_at_least_three_w281
end Erdos287
