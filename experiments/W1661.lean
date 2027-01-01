module
public import W1660
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1661P : Nat := 634789999
def w1661H : Nat := w1661P^404
def w1661N : Nat := 2*w1661H
def w1661Q : Nat := w1661N-1
def w1661U : Nat := 13590*(w1661Q/5000)
private theorem w1661BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1661BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1661BasePrime5689 : Nat.Prime 5689 := by norm_num
private theorem w1661BasePrime6199 : Nat.Prime 6199 := by norm_num
private theorem w1661BasePrime634789999 : Nat.Prime 634789999 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(5689,1),(6199,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1661BasePrime2 | exact w1661BasePrime3 | exact w1661BasePrime5689 | exact w1661BasePrime6199
  · decide +kernel
theorem w1661PrimeP : w1661P.Prime := w1661BasePrime634789999
theorem w1661PrimeQ : w1661Q.Prime :=
  companion_pair_pocklington w1661P 404 w1661Q w1661N 5 11816 w1661PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1661Window : intervalExcluded (w1661Q+1) w1661U :=
  prime_power_adjacent_window_both w1661Q 0 w1661P 403 w1661Q w1661U 2 5
    w1661PrimeQ w1661PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1661Complete : intervalExcluded 2 w1661U :=
  intervalExcluded_join _ _ _ _ w1660Complete w1661Window (by decide +kernel)
theorem gap_at_least_three_w1661 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1661U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1661Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1661PrimeQ
#print axioms w1661Window
#print axioms gap_at_least_three_w1661
end Erdos287
