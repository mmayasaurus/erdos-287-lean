module
public import W1465
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1466P : Nat := 7002409
def w1466H : Nat := w1466P^514
def w1466N : Nat := 2*w1466H
def w1466Q : Nat := w1466N-1
def w1466U : Nat := 13590*(w1466Q/5000)
private theorem w1466BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1466BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1466BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1466BasePrime41681 : Nat.Prime 41681 := by norm_num
private theorem w1466BasePrime7002409 : Nat.Prime 7002409 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,3),(3,1),(7,1),(41681,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1466BasePrime2 | exact w1466BasePrime3 | exact w1466BasePrime7 | exact w1466BasePrime41681
  · decide +kernel
theorem w1466PrimeP : w1466P.Prime := w1466BasePrime7002409
theorem w1466PrimeQ : w1466Q.Prime :=
  companion_pair_pocklington w1466P 514 w1466Q w1466N 11 11691 w1466PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1466Window : intervalExcluded (w1466Q+1) w1466U :=
  prime_power_adjacent_window_both w1466Q 0 w1466P 513 w1466Q w1466U 2 5
    w1466PrimeQ w1466PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1466Complete : intervalExcluded 2 w1466U :=
  intervalExcluded_join _ _ _ _ w1465Complete w1466Window (by decide +kernel)
theorem gap_at_least_three_w1466 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1466U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1466Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1466PrimeQ
#print axioms w1466Window
#print axioms gap_at_least_three_w1466
end Erdos287
