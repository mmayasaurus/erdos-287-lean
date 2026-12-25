module
public import W550
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w551P : Nat := 564989500121
def w551H : Nat := w551P^285
def w551N : Nat := 4*w551H
def w551Q : Nat := w551N-1
def w551U : Nat := 13590*(w551Q/5000)
private theorem w551BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w551BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w551BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w551BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w551BasePrime797647 : Nat.Prime 797647 := by norm_num
private theorem w551BasePrime3190589 : Nat.Prime 3190589 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(797647,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w551BasePrime2 | exact w551BasePrime797647
  · decide +kernel
private theorem w551BasePrime564989500121 : Nat.Prime 564989500121 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(19,1),(233,1),(3190589,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w551BasePrime2 | exact w551BasePrime5 | exact w551BasePrime19 | exact w551BasePrime233 | exact w551BasePrime3190589
  · decide +kernel
theorem w551PrimeP : w551P.Prime := w551BasePrime564989500121
theorem w551PrimeQ : w551Q.Prime :=
  companion_pair_pocklington w551P 285 w551Q w551N 3 11130 w551PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w551Window : intervalExcluded (w551Q+1) w551U :=
  prime_power_adjacent_window_both w551Q 0 w551P 284 w551Q w551U 2 10
    w551PrimeQ w551PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w551Complete : intervalExcluded 2 w551U :=
  intervalExcluded_join _ _ _ _ w550Complete w551Window (by decide +kernel)
theorem gap_at_least_three_w551 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w551U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w551Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w551PrimeQ
#print axioms w551Window
#print axioms gap_at_least_three_w551
end Erdos287
