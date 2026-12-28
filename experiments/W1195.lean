module
public import W1194
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1195P : Nat := 2416157
def w1195H : Nat := w1195P^544
def w1195N : Nat := 2*w1195H
def w1195Q : Nat := w1195N-1
def w1195U : Nat := 13590*(w1195Q/5000)
private theorem w1195BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1195BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w1195BasePrime3617 : Nat.Prime 3617 := by norm_num
private theorem w1195BasePrime2416157 : Nat.Prime 2416157 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(167,1),(3617,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1195BasePrime2 | exact w1195BasePrime167 | exact w1195BasePrime3617
  · decide +kernel
theorem w1195PrimeP : w1195P.Prime := w1195BasePrime2416157
theorem w1195PrimeQ : w1195Q.Prime :=
  companion_pair_pocklington w1195P 544 w1195Q w1195N 5 11538 w1195PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1195Window : intervalExcluded (w1195Q+1) w1195U :=
  prime_power_adjacent_window_both w1195Q 0 w1195P 543 w1195Q w1195U 2 5
    w1195PrimeQ w1195PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1195Complete : intervalExcluded 2 w1195U :=
  intervalExcluded_join _ _ _ _ w1194Complete w1195Window (by decide +kernel)
theorem gap_at_least_three_w1195 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1195U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1195Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1195PrimeQ
#print axioms w1195Window
#print axioms gap_at_least_three_w1195
end Erdos287
