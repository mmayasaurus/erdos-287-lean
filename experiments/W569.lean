module
public import W568
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w569P : Nat := 1635303361
def w569H : Nat := w569P^364
def w569N : Nat := 2*w569H
def w569Q : Nat := w569N-1
def w569U : Nat := 13590*(w569Q/5000)
private theorem w569BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w569BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w569BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w569BasePrime853 : Nat.Prime 853 := by norm_num
private theorem w569BasePrime1997 : Nat.Prime 1997 := by norm_num
private theorem w569BasePrime1635303361 : Nat.Prime 1635303361 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,6),(3,1),(5,1),(853,1),(1997,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w569BasePrime2 | exact w569BasePrime3 | exact w569BasePrime5 | exact w569BasePrime853 | exact w569BasePrime1997
  · decide +kernel
theorem w569PrimeP : w569P.Prime := w569BasePrime1635303361
theorem w569PrimeQ : w569Q.Prime :=
  companion_pair_pocklington w569P 364 w569Q w569N 11 11143 w569PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w569Window : intervalExcluded (w569Q+1) w569U :=
  prime_power_adjacent_window_both w569Q 0 w569P 363 w569Q w569U 2 5
    w569PrimeQ w569PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w569Complete : intervalExcluded 2 w569U :=
  intervalExcluded_join _ _ _ _ w568Complete w569Window (by decide +kernel)
theorem gap_at_least_three_w569 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w569U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w569Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w569PrimeQ
#print axioms w569Window
#print axioms gap_at_least_three_w569
end Erdos287
