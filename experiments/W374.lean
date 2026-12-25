module
public import W373
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w374P : Nat := 87222997
def w374H : Nat := w374P^418
def w374N : Nat := 2*w374H
def w374Q : Nat := w374N-1
def w374U : Nat := 13590*(w374Q/5000)
private theorem w374BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w374BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w374BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w374BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w374BasePrime18217 : Nat.Prime 18217 := by norm_num
private theorem w374BasePrime87222997 : Nat.Prime 87222997 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(7,1),(19,1),(18217,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w374BasePrime2 | exact w374BasePrime3 | exact w374BasePrime7 | exact w374BasePrime19 | exact w374BasePrime18217
  · decide +kernel
theorem w374PrimeP : w374P.Prime := w374BasePrime87222997
theorem w374PrimeQ : w374Q.Prime :=
  companion_pair_pocklington w374P 418 w374Q w374N 3 11029 w374PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w374Window : intervalExcluded (w374Q+1) w374U :=
  prime_power_adjacent_window_both w374Q 0 w374P 417 w374Q w374U 2 5
    w374PrimeQ w374PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w374Complete : intervalExcluded 2 w374U :=
  intervalExcluded_join _ _ _ _ w373Complete w374Window (by decide +kernel)
theorem gap_at_least_three_w374 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w374U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w374Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w374PrimeQ
#print axioms w374Window
#print axioms gap_at_least_three_w374
end Erdos287
