module
public import W672
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w673P : Nat := 16676749
def w673H : Nat := w673P^467
def w673N : Nat := 2*w673H
def w673Q : Nat := w673N-1
def w673U : Nat := 13590*(w673Q/5000)
private theorem w673BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w673BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w673BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w673BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w673BasePrime1831 : Nat.Prime 1831 := by norm_num
private theorem w673BasePrime16676749 : Nat.Prime 16676749 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(11,1),(23,1),(1831,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w673BasePrime2 | exact w673BasePrime3 | exact w673BasePrime11 | exact w673BasePrime23 | exact w673BasePrime1831
  · decide +kernel
theorem w673PrimeP : w673P.Prime := w673BasePrime16676749
theorem w673PrimeQ : w673Q.Prime :=
  companion_pair_pocklington w673P 467 w673Q w673N 3 11206 w673PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w673Window : intervalExcluded (w673Q+1) w673U :=
  prime_power_adjacent_window_both w673Q 0 w673P 466 w673Q w673U 2 5
    w673PrimeQ w673PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w673Complete : intervalExcluded 2 w673U :=
  intervalExcluded_join _ _ _ _ w672Complete w673Window (by decide +kernel)
theorem gap_at_least_three_w673 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w673U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w673Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w673PrimeQ
#print axioms w673Window
#print axioms gap_at_least_three_w673
end Erdos287
