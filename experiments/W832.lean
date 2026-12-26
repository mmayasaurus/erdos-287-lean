module
public import W831
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w832P : Nat := 1939097
def w832H : Nat := w832P^541
def w832N : Nat := 4*w832H
def w832Q : Nat := w832N-1
def w832U : Nat := 13590*(w832Q/5000)
private theorem w832BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w832BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w832BasePrime6551 : Nat.Prime 6551 := by norm_num
private theorem w832BasePrime1939097 : Nat.Prime 1939097 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(37,1),(6551,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w832BasePrime2 | exact w832BasePrime37 | exact w832BasePrime6551
  · decide +kernel
theorem w832PrimeP : w832P.Prime := w832BasePrime1939097
theorem w832PrimeQ : w832Q.Prime :=
  companion_pair_pocklington w832P 541 w832Q w832N 3 11303 w832PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w832Window : intervalExcluded (w832Q+1) w832U :=
  prime_power_adjacent_window_both w832Q 0 w832P 540 w832Q w832U 2 10
    w832PrimeQ w832PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w832Complete : intervalExcluded 2 w832U :=
  intervalExcluded_join _ _ _ _ w831Complete w832Window (by decide +kernel)
theorem gap_at_least_three_w832 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w832U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w832Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w832PrimeQ
#print axioms w832Window
#print axioms gap_at_least_three_w832
end Erdos287
