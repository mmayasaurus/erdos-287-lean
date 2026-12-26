module
public import W715
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w716P : Nat := 599029168321
def w716H : Nat := w716P^287
def w716N : Nat := 8*w716H
def w716Q : Nat := w716N-1
def w716U : Nat := 13590*(w716Q/5000)
private theorem w716BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w716BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w716BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w716BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w716BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w716BasePrime487 : Nat.Prime 487 := by norm_num
private theorem w716BasePrime947 : Nat.Prime 947 := by norm_num
private theorem w716BasePrime599029168321 : Nat.Prime 599029168321 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,6),(3,2),(5,1),(11,1),(41,1),(487,1),(947,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w716BasePrime2 | exact w716BasePrime3 | exact w716BasePrime5 | exact w716BasePrime11 | exact w716BasePrime41 | exact w716BasePrime487 | exact w716BasePrime947
  · decide +kernel
theorem w716PrimeP : w716P.Prime := w716BasePrime599029168321
theorem w716PrimeQ : w716Q.Prime :=
  companion_pair_pocklington w716P 287 w716Q w716N 3 11233 w716PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w716Window : intervalExcluded (w716Q+1) w716U :=
  prime_power_adjacent_window_both w716Q 0 w716P 286 w716Q w716U 2 21
    w716PrimeQ w716PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w716Complete : intervalExcluded 2 w716U :=
  intervalExcluded_join _ _ _ _ w715Complete w716Window (by decide +kernel)
theorem gap_at_least_three_w716 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w716U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w716Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w716PrimeQ
#print axioms w716Window
#print axioms gap_at_least_three_w716
end Erdos287
