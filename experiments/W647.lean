module
public import W646
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w647P : Nat := 37036283
def w647H : Nat := w647P^445
def w647N : Nat := 4*w647H
def w647Q : Nat := w647N-1
def w647U : Nat := 13590*(w647Q/5000)
private theorem w647BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w647BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w647BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w647BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w647BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w647BasePrime37036283 : Nat.Prime 37036283 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(19,1),(47,1),(89,1),(233,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w647BasePrime2 | exact w647BasePrime19 | exact w647BasePrime47 | exact w647BasePrime89 | exact w647BasePrime233
  · decide +kernel
theorem w647PrimeP : w647P.Prime := w647BasePrime37036283
theorem w647PrimeQ : w647Q.Prime :=
  companion_pair_pocklington w647P 445 w647Q w647N 4 11192 w647PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w647Window : intervalExcluded (w647Q+1) w647U :=
  prime_power_adjacent_window_both w647Q 0 w647P 444 w647Q w647U 2 10
    w647PrimeQ w647PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w647Complete : intervalExcluded 2 w647U :=
  intervalExcluded_join _ _ _ _ w646Complete w647Window (by decide +kernel)
theorem gap_at_least_three_w647 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w647U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w647Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w647PrimeQ
#print axioms w647Window
#print axioms gap_at_least_three_w647
end Erdos287
