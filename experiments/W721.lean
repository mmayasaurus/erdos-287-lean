module
public import W720
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w721P : Nat := 297338567
def w721H : Nat := w721P^399
def w721N : Nat := 4*w721H
def w721Q : Nat := w721N-1
def w721U : Nat := 13590*(w721Q/5000)
private theorem w721BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w721BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w721BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w721BasePrime104623 : Nat.Prime 104623 := by norm_num
private theorem w721BasePrime297338567 : Nat.Prime 297338567 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,2),(29,1),(104623,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w721BasePrime2 | exact w721BasePrime7 | exact w721BasePrime29 | exact w721BasePrime104623
  · decide +kernel
theorem w721PrimeP : w721P.Prime := w721BasePrime297338567
theorem w721PrimeQ : w721Q.Prime :=
  companion_pair_pocklington w721P 399 w721Q w721N 4 11234 w721PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w721Window : intervalExcluded (w721Q+1) w721U :=
  prime_power_adjacent_window_both w721Q 0 w721P 398 w721Q w721U 2 10
    w721PrimeQ w721PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w721Complete : intervalExcluded 2 w721U :=
  intervalExcluded_join _ _ _ _ w720Complete w721Window (by decide +kernel)
theorem gap_at_least_three_w721 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w721U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w721Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w721PrimeQ
#print axioms w721Window
#print axioms gap_at_least_three_w721
end Erdos287
