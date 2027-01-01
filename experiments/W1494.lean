module
public import W1493
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1494P : Nat := 4179863
def w1494H : Nat := w1494P^532
def w1494N : Nat := 6*w1494H
def w1494Q : Nat := w1494N+1
def w1494U : Nat := 13590*(w1494N/5000)
private theorem w1494BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1494BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1494BasePrime31193 : Nat.Prime 31193 := by norm_num
private theorem w1494BasePrime4179863 : Nat.Prime 4179863 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(67,1),(31193,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1494BasePrime2 | exact w1494BasePrime67 | exact w1494BasePrime31193
  · decide +kernel
theorem w1494PrimeP : w1494P.Prime := w1494BasePrime4179863
theorem w1494PrimeQ : w1494Q.Prime :=
  prime_power_pocklington_fast w1494P 532 w1494Q 2 w1494PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1494Window : intervalExcluded (w1494N+1) w1494U :=
  prime_power_adjacent_window w1494P 531 w1494Q w1494N w1494U 16 2
    w1494PrimeP w1494PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1494Complete : intervalExcluded 2 w1494U :=
  intervalExcluded_join _ _ _ _ w1493Complete w1494Window (by decide +kernel)
theorem gap_at_least_three_w1494 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1494U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1494Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1494PrimeQ
#print axioms w1494Window
#print axioms gap_at_least_three_w1494
end Erdos287
