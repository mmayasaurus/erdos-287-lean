module
public import W556
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w557P : Nat := 3954281
def w557H : Nat := w557P^508
def w557N : Nat := 2*w557H
def w557Q : Nat := w557N-1
def w557U : Nat := 13590*(w557Q/5000)
private theorem w557BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w557BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w557BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w557BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w557BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w557BasePrime3954281 : Nat.Prime 3954281 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(11,2),(19,1),(43,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w557BasePrime2 | exact w557BasePrime5 | exact w557BasePrime11 | exact w557BasePrime19 | exact w557BasePrime43
  · decide +kernel
theorem w557PrimeP : w557P.Prime := w557BasePrime3954281
theorem w557PrimeQ : w557Q.Prime :=
  companion_pair_pocklington w557P 508 w557Q w557N 5 11135 w557PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w557Window : intervalExcluded (w557Q+1) w557U :=
  prime_power_adjacent_window_both w557Q 0 w557P 507 w557Q w557U 2 5
    w557PrimeQ w557PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w557Complete : intervalExcluded 2 w557U :=
  intervalExcluded_join _ _ _ _ w556Complete w557Window (by decide +kernel)
theorem gap_at_least_three_w557 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w557U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w557Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w557PrimeQ
#print axioms w557Window
#print axioms gap_at_least_three_w557
end Erdos287
