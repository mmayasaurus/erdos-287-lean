module
public import W1007
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1008P : Nat := 27407827
def w1008H : Nat := w1008P^462
def w1008N : Nat := 2*w1008H
def w1008Q : Nat := w1008N-1
def w1008U : Nat := 13590*(w1008Q/5000)
private theorem w1008BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1008BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1008BasePrime1109 : Nat.Prime 1109 := by norm_num
private theorem w1008BasePrime1373 : Nat.Prime 1373 := by norm_num
private theorem w1008BasePrime27407827 : Nat.Prime 27407827 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(1109,1),(1373,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1008BasePrime2 | exact w1008BasePrime3 | exact w1008BasePrime1109 | exact w1008BasePrime1373
  · decide +kernel
theorem w1008PrimeP : w1008P.Prime := w1008BasePrime27407827
theorem w1008PrimeQ : w1008Q.Prime :=
  companion_pair_pocklington w1008P 462 w1008Q w1008N 3 11418 w1008PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1008Window : intervalExcluded (w1008Q+1) w1008U :=
  prime_power_adjacent_window_both w1008Q 0 w1008P 461 w1008Q w1008U 2 5
    w1008PrimeQ w1008PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1008Complete : intervalExcluded 2 w1008U :=
  intervalExcluded_join _ _ _ _ w1007Complete w1008Window (by decide +kernel)
theorem gap_at_least_three_w1008 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1008U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1008Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1008PrimeQ
#print axioms w1008Window
#print axioms gap_at_least_three_w1008
end Erdos287
