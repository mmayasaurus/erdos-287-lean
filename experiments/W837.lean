module
public import W836
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w837P : Nat := 40861517
def w837H : Nat := w837P^447
def w837N : Nat := 6*w837H
def w837Q : Nat := w837N-1
def w837U : Nat := 13590*(w837Q/5000)
private theorem w837BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w837BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w837BasePrime192743 : Nat.Prime 192743 := by norm_num
private theorem w837BasePrime40861517 : Nat.Prime 40861517 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(53,1),(192743,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w837BasePrime2 | exact w837BasePrime53 | exact w837BasePrime192743
  · decide +kernel
theorem w837PrimeP : w837P.Prime := w837BasePrime40861517
theorem w837PrimeQ : w837Q.Prime :=
  companion_pair_pocklington w837P 447 w837Q w837N 3 11306 w837PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w837Window : intervalExcluded (w837Q+1) w837U :=
  prime_power_adjacent_window_both w837Q 0 w837P 446 w837Q w837U 2 16
    w837PrimeQ w837PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w837Complete : intervalExcluded 2 w837U :=
  intervalExcluded_join _ _ _ _ w836Complete w837Window (by decide +kernel)
theorem gap_at_least_three_w837 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w837U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w837Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w837PrimeQ
#print axioms w837Window
#print axioms gap_at_least_three_w837
end Erdos287
