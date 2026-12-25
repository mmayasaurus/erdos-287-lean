module
public import W380
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w381P : Nat := 17833747
def w381H : Nat := w381P^458
def w381N : Nat := 2*w381H
def w381Q : Nat := w381N-1
def w381U : Nat := 13590*(w381Q/5000)
private theorem w381BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w381BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w381BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w381BasePrime60659 : Nat.Prime 60659 := by norm_num
private theorem w381BasePrime17833747 : Nat.Prime 17833747 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,2),(60659,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w381BasePrime2 | exact w381BasePrime3 | exact w381BasePrime7 | exact w381BasePrime60659
  · decide +kernel
theorem w381PrimeP : w381P.Prime := w381BasePrime17833747
theorem w381PrimeQ : w381Q.Prime :=
  companion_pair_pocklington w381P 458 w381Q w381N 3 11035 w381PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w381Window : intervalExcluded (w381Q+1) w381U :=
  prime_power_adjacent_window_both w381Q 0 w381P 457 w381Q w381U 2 5
    w381PrimeQ w381PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w381Complete : intervalExcluded 2 w381U :=
  intervalExcluded_join _ _ _ _ w380Complete w381Window (by decide +kernel)
theorem gap_at_least_three_w381 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w381U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w381Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w381PrimeQ
#print axioms w381Window
#print axioms gap_at_least_three_w381
end Erdos287
