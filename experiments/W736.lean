module
public import W735
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w736P : Nat := 273817153
def w736H : Nat := w736P^401
def w736N : Nat := 6*w736H
def w736Q : Nat := w736N-1
def w736U : Nat := 13590*(w736Q/5000)
private theorem w736BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w736BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w736BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w736BasePrime22637 : Nat.Prime 22637 := by norm_num
private theorem w736BasePrime273817153 : Nat.Prime 273817153 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,6),(3,3),(7,1),(22637,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w736BasePrime2 | exact w736BasePrime3 | exact w736BasePrime7 | exact w736BasePrime22637
  · decide +kernel
theorem w736PrimeP : w736P.Prime := w736BasePrime273817153
theorem w736PrimeQ : w736Q.Prime :=
  companion_pair_pocklington w736P 401 w736Q w736N 3 11244 w736PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w736Window : intervalExcluded (w736Q+1) w736U :=
  prime_power_adjacent_window_both w736Q 0 w736P 400 w736Q w736U 2 16
    w736PrimeQ w736PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w736Complete : intervalExcluded 2 w736U :=
  intervalExcluded_join _ _ _ _ w735Complete w736Window (by decide +kernel)
theorem gap_at_least_three_w736 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w736U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w736Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w736PrimeQ
#print axioms w736Window
#print axioms gap_at_least_three_w736
end Erdos287
