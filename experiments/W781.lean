module
public import W780
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w781P : Nat := 91422467
def w781H : Nat := w781P^426
def w781N : Nat := 2*w781H
def w781Q : Nat := w781N-1
def w781U : Nat := 13590*(w781Q/5000)
private theorem w781BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w781BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w781BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w781BasePrime3001 : Nat.Prime 3001 := by norm_num
private theorem w781BasePrime45711233 : Nat.Prime 45711233 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,7),(7,1),(17,1),(3001,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w781BasePrime2 | exact w781BasePrime7 | exact w781BasePrime17 | exact w781BasePrime3001
  · decide +kernel
private theorem w781BasePrime91422467 : Nat.Prime 91422467 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(45711233,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w781BasePrime2 | exact w781BasePrime45711233
  · decide +kernel
theorem w781PrimeP : w781P.Prime := w781BasePrime91422467
theorem w781PrimeQ : w781Q.Prime :=
  companion_pair_pocklington w781P 426 w781Q w781N 3 11269 w781PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w781Window : intervalExcluded (w781Q+1) w781U :=
  prime_power_adjacent_window_both w781Q 0 w781P 425 w781Q w781U 2 5
    w781PrimeQ w781PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w781Complete : intervalExcluded 2 w781U :=
  intervalExcluded_join _ _ _ _ w780Complete w781Window (by decide +kernel)
theorem gap_at_least_three_w781 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w781U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w781Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w781PrimeQ
#print axioms w781Window
#print axioms gap_at_least_three_w781
end Erdos287
