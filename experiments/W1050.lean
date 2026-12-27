module
public import W1049
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1050P : Nat := 57175837
def w1050H : Nat := w1050P^444
def w1050N : Nat := 2*w1050H
def w1050Q : Nat := w1050N-1
def w1050U : Nat := 13590*(w1050Q/5000)
private theorem w1050BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1050BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1050BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w1050BasePrime29231 : Nat.Prime 29231 := by norm_num
private theorem w1050BasePrime57175837 : Nat.Prime 57175837 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(163,1),(29231,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1050BasePrime2 | exact w1050BasePrime3 | exact w1050BasePrime163 | exact w1050BasePrime29231
  · decide +kernel
theorem w1050PrimeP : w1050P.Prime := w1050BasePrime57175837
theorem w1050PrimeQ : w1050Q.Prime :=
  companion_pair_pocklington w1050P 444 w1050Q w1050N 15 11444 w1050PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1050Window : intervalExcluded (w1050Q+1) w1050U :=
  prime_power_adjacent_window_both w1050Q 0 w1050P 443 w1050Q w1050U 2 5
    w1050PrimeQ w1050PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1050Complete : intervalExcluded 2 w1050U :=
  intervalExcluded_join _ _ _ _ w1049Complete w1050Window (by decide +kernel)
theorem gap_at_least_three_w1050 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1050U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1050Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1050PrimeQ
#print axioms w1050Window
#print axioms gap_at_least_three_w1050
end Erdos287
