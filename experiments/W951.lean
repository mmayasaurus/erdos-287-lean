module
public import W950
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w951P : Nat := 3444431
def w951H : Nat := w951P^524
def w951N : Nat := 2*w951H
def w951Q : Nat := w951N-1
def w951U : Nat := 13590*(w951Q/5000)
private theorem w951BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w951BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w951BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w951BasePrime173 : Nat.Prime 173 := by norm_num
private theorem w951BasePrime181 : Nat.Prime 181 := by norm_num
private theorem w951BasePrime3444431 : Nat.Prime 3444431 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(11,1),(173,1),(181,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w951BasePrime2 | exact w951BasePrime5 | exact w951BasePrime11 | exact w951BasePrime173 | exact w951BasePrime181
  · decide +kernel
theorem w951PrimeP : w951P.Prime := w951BasePrime3444431
theorem w951PrimeQ : w951Q.Prime :=
  companion_pair_pocklington w951P 524 w951Q w951N 5 11382 w951PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w951Window : intervalExcluded (w951Q+1) w951U :=
  prime_power_adjacent_window_both w951Q 0 w951P 523 w951Q w951U 2 5
    w951PrimeQ w951PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w951Complete : intervalExcluded 2 w951U :=
  intervalExcluded_join _ _ _ _ w950Complete w951Window (by decide +kernel)
theorem gap_at_least_three_w951 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w951U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w951Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w951PrimeQ
#print axioms w951Window
#print axioms gap_at_least_three_w951
end Erdos287
