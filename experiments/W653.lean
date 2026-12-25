module
public import W652
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w653P : Nat := 2410559
def w653H : Nat := w653P^528
def w653N : Nat := 2*w653H
def w653Q : Nat := w653N-1
def w653U : Nat := 13590*(w653Q/5000)
private theorem w653BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w653BasePrime181 : Nat.Prime 181 := by norm_num
private theorem w653BasePrime6659 : Nat.Prime 6659 := by norm_num
private theorem w653BasePrime2410559 : Nat.Prime 2410559 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(181,1),(6659,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w653BasePrime2 | exact w653BasePrime181 | exact w653BasePrime6659
  · decide +kernel
theorem w653PrimeP : w653P.Prime := w653BasePrime2410559
theorem w653PrimeQ : w653Q.Prime :=
  companion_pair_pocklington w653P 528 w653Q w653N 17 11197 w653PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w653Window : intervalExcluded (w653Q+1) w653U :=
  prime_power_adjacent_window_both w653Q 0 w653P 527 w653Q w653U 2 5
    w653PrimeQ w653PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w653Complete : intervalExcluded 2 w653U :=
  intervalExcluded_join _ _ _ _ w652Complete w653Window (by decide +kernel)
theorem gap_at_least_three_w653 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w653U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w653Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w653PrimeQ
#print axioms w653Window
#print axioms gap_at_least_three_w653
end Erdos287
