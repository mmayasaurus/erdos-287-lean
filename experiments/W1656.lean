module
public import W1655
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1656P : Nat := 60193807
def w1656H : Nat := w1656P^457
def w1656N : Nat := 2*w1656H
def w1656Q : Nat := w1656N-1
def w1656U : Nat := 13590*(w1656Q/5000)
private theorem w1656BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1656BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1656BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1656BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1656BasePrime7393 : Nat.Prime 7393 := by norm_num
private theorem w1656BasePrime60193807 : Nat.Prime 60193807 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(23,1),(59,1),(7393,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1656BasePrime2 | exact w1656BasePrime3 | exact w1656BasePrime23 | exact w1656BasePrime59 | exact w1656BasePrime7393
  · decide +kernel
theorem w1656PrimeP : w1656P.Prime := w1656BasePrime60193807
theorem w1656PrimeQ : w1656Q.Prime :=
  companion_pair_pocklington w1656P 457 w1656Q w1656N 3 11813 w1656PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1656Window : intervalExcluded (w1656Q+1) w1656U :=
  prime_power_adjacent_window_both w1656Q 0 w1656P 456 w1656Q w1656U 2 5
    w1656PrimeQ w1656PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1656Complete : intervalExcluded 2 w1656U :=
  intervalExcluded_join _ _ _ _ w1655Complete w1656Window (by decide +kernel)
theorem gap_at_least_three_w1656 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1656U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1656Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1656PrimeQ
#print axioms w1656Window
#print axioms gap_at_least_three_w1656
end Erdos287
