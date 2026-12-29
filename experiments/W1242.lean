module
public import W1241
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1242P : Nat := 11397431813
def w1242H : Nat := w1242P^346
def w1242N : Nat := 8*w1242H
def w1242Q : Nat := w1242N-1
def w1242U : Nat := 13590*(w1242Q/5000)
private theorem w1242BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1242BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1242BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1242BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1242BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1242BasePrime313 : Nat.Prime 313 := by norm_num
private theorem w1242BasePrime1061 : Nat.Prime 1061 := by norm_num
private theorem w1242BasePrime219181381 : Nat.Prime 219181381 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,2),(3,1),(5,1),(11,1),(313,1),(1061,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1242BasePrime2 | exact w1242BasePrime3 | exact w1242BasePrime5 | exact w1242BasePrime11 | exact w1242BasePrime313 | exact w1242BasePrime1061
  · decide +kernel
private theorem w1242BasePrime11397431813 : Nat.Prime 11397431813 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(13,1),(219181381,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1242BasePrime2 | exact w1242BasePrime13 | exact w1242BasePrime219181381
  · decide +kernel
theorem w1242PrimeP : w1242P.Prime := w1242BasePrime11397431813
theorem w1242PrimeQ : w1242Q.Prime :=
  companion_pair_pocklington w1242P 346 w1242Q w1242N 4 11564 w1242PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1242Window : intervalExcluded (w1242Q+1) w1242U :=
  prime_power_adjacent_window_both w1242Q 0 w1242P 345 w1242Q w1242U 2 21
    w1242PrimeQ w1242PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1242Complete : intervalExcluded 2 w1242U :=
  intervalExcluded_join _ _ _ _ w1241Complete w1242Window (by decide +kernel)
theorem gap_at_least_three_w1242 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1242U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1242Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1242PrimeQ
#print axioms w1242Window
#print axioms gap_at_least_three_w1242
end Erdos287
