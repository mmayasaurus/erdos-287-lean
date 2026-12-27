module
public import W868
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w869P : Nat := 567059046247
def w869H : Nat := w869P^290
def w869N : Nat := 2*w869H
def w869Q : Nat := w869N-1
def w869U : Nat := 13590*(w869Q/5000)
private theorem w869BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w869BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w869BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w869BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w869BasePrime397 : Nat.Prime 397 := by norm_num
private theorem w869BasePrime4241 : Nat.Prime 4241 := by norm_num
private theorem w869BasePrime567059046247 : Nat.Prime 567059046247 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,7),(7,1),(11,1),(397,1),(4241,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w869BasePrime2 | exact w869BasePrime3 | exact w869BasePrime7 | exact w869BasePrime11 | exact w869BasePrime397 | exact w869BasePrime4241
  · decide +kernel
theorem w869PrimeP : w869P.Prime := w869BasePrime567059046247
theorem w869PrimeQ : w869Q.Prime :=
  companion_pair_pocklington w869P 290 w869Q w869N 3 11325 w869PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w869Window : intervalExcluded (w869Q+1) w869U :=
  prime_power_adjacent_window_both w869Q 0 w869P 289 w869Q w869U 2 5
    w869PrimeQ w869PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w869Complete : intervalExcluded 2 w869U :=
  intervalExcluded_join _ _ _ _ w868Complete w869Window (by decide +kernel)
theorem gap_at_least_three_w869 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w869U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w869Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w869PrimeQ
#print axioms w869Window
#print axioms gap_at_least_three_w869
end Erdos287
