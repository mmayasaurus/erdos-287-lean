module
public import W874
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w875P : Nat := 28930879
def w875H : Nat := w875P^457
def w875N : Nat := 2*w875H
def w875Q : Nat := w875N-1
def w875U : Nat := 13590*(w875Q/5000)
private theorem w875BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w875BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w875BasePrime535757 : Nat.Prime 535757 := by norm_num
private theorem w875BasePrime28930879 : Nat.Prime 28930879 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,3),(535757,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w875BasePrime2 | exact w875BasePrime3 | exact w875BasePrime535757
  · decide +kernel
theorem w875PrimeP : w875P.Prime := w875BasePrime28930879
theorem w875PrimeQ : w875Q.Prime :=
  companion_pair_pocklington w875P 457 w875Q w875N 3 11330 w875PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w875Window : intervalExcluded (w875Q+1) w875U :=
  prime_power_adjacent_window_both w875Q 0 w875P 456 w875Q w875U 2 5
    w875PrimeQ w875PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w875Complete : intervalExcluded 2 w875U :=
  intervalExcluded_join _ _ _ _ w874Complete w875Window (by decide +kernel)
theorem gap_at_least_three_w875 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w875U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w875Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w875PrimeQ
#print axioms w875Window
#print axioms gap_at_least_three_w875
end Erdos287
