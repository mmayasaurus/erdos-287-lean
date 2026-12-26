module
public import W698
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w699P : Nat := 181736281
def w699H : Nat := w699P^409
def w699N : Nat := 2*w699H
def w699Q : Nat := w699N-1
def w699U : Nat := 13590*(w699Q/5000)
private theorem w699BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w699BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w699BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w699BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w699BasePrime45893 : Nat.Prime 45893 := by norm_num
private theorem w699BasePrime181736281 : Nat.Prime 181736281 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,3),(3,2),(5,1),(11,1),(45893,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w699BasePrime2 | exact w699BasePrime3 | exact w699BasePrime5 | exact w699BasePrime11 | exact w699BasePrime45893
  · decide +kernel
theorem w699PrimeP : w699P.Prime := w699BasePrime181736281
theorem w699PrimeQ : w699Q.Prime :=
  companion_pair_pocklington w699P 409 w699Q w699N 17 11224 w699PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w699Window : intervalExcluded (w699Q+1) w699U :=
  prime_power_adjacent_window_both w699Q 0 w699P 408 w699Q w699U 2 5
    w699PrimeQ w699PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w699Complete : intervalExcluded 2 w699U :=
  intervalExcluded_join _ _ _ _ w698Complete w699Window (by decide +kernel)
theorem gap_at_least_three_w699 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w699U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w699Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w699PrimeQ
#print axioms w699Window
#print axioms gap_at_least_three_w699
end Erdos287
