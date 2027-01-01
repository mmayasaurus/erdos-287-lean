module
public import W1565
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1566P : Nat := 49149101
def w1566H : Nat := w1566P^460
def w1566N : Nat := 2*w1566H
def w1566Q : Nat := w1566N-1
def w1566U : Nat := 13590*(w1566Q/5000)
private theorem w1566BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1566BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1566BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1566BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1566BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1566BasePrime491 : Nat.Prime 491 := by norm_num
private theorem w1566BasePrime49149101 : Nat.Prime 49149101 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,2),(7,1),(11,1),(13,1),(491,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1566BasePrime2 | exact w1566BasePrime5 | exact w1566BasePrime7 | exact w1566BasePrime11 | exact w1566BasePrime13 | exact w1566BasePrime491
  · decide +kernel
theorem w1566PrimeP : w1566P.Prime := w1566BasePrime49149101
theorem w1566PrimeQ : w1566Q.Prime :=
  companion_pair_pocklington w1566P 460 w1566Q w1566N 21 11756 w1566PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1566Window : intervalExcluded (w1566Q+1) w1566U :=
  prime_power_adjacent_window_both w1566Q 0 w1566P 459 w1566Q w1566U 2 5
    w1566PrimeQ w1566PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1566Complete : intervalExcluded 2 w1566U :=
  intervalExcluded_join _ _ _ _ w1565Complete w1566Window (by decide +kernel)
theorem gap_at_least_three_w1566 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1566U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1566Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1566PrimeQ
#print axioms w1566Window
#print axioms gap_at_least_three_w1566
end Erdos287
