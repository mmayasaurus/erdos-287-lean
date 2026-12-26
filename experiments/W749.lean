module
public import W748
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w749P : Nat := 32852529421
def w749H : Nat := w749P^322
def w749N : Nat := 2*w749H
def w749Q : Nat := w749N-1
def w749U : Nat := 13590*(w749Q/5000)
private theorem w749BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w749BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w749BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w749BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w749BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w749BasePrime54121 : Nat.Prime 54121 := by norm_num
private theorem w749BasePrime32852529421 : Nat.Prime 32852529421 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=38) (factorization:=[(2,2),(3,1),(5,1),(67,1),(151,1),(54121,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w749BasePrime2 | exact w749BasePrime3 | exact w749BasePrime5 | exact w749BasePrime67 | exact w749BasePrime151 | exact w749BasePrime54121
  · decide +kernel
theorem w749PrimeP : w749P.Prime := w749BasePrime32852529421
theorem w749PrimeQ : w749Q.Prime :=
  companion_pair_pocklington w749P 322 w749Q w749N 5 11252 w749PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w749Window : intervalExcluded (w749Q+1) w749U :=
  prime_power_adjacent_window_both w749Q 0 w749P 321 w749Q w749U 2 5
    w749PrimeQ w749PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w749Complete : intervalExcluded 2 w749U :=
  intervalExcluded_join _ _ _ _ w748Complete w749Window (by decide +kernel)
theorem gap_at_least_three_w749 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w749U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w749Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w749PrimeQ
#print axioms w749Window
#print axioms gap_at_least_three_w749
end Erdos287
