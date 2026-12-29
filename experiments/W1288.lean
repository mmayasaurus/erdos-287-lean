module
public import W1287
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1288P : Nat := 3122381
def w1288H : Nat := w1288P^537
def w1288N : Nat := 4*w1288H
def w1288Q : Nat := w1288N-1
def w1288U : Nat := 13590*(w1288Q/5000)
private theorem w1288BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1288BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1288BasePrime156119 : Nat.Prime 156119 := by norm_num
private theorem w1288BasePrime3122381 : Nat.Prime 3122381 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(156119,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1288BasePrime2 | exact w1288BasePrime5 | exact w1288BasePrime156119
  · decide +kernel
theorem w1288PrimeP : w1288P.Prime := w1288BasePrime3122381
theorem w1288PrimeQ : w1288Q.Prime :=
  companion_pair_pocklington w1288P 537 w1288Q w1288N 3 11589 w1288PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1288Window : intervalExcluded (w1288Q+1) w1288U :=
  prime_power_adjacent_window_both w1288Q 0 w1288P 536 w1288Q w1288U 2 10
    w1288PrimeQ w1288PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1288Complete : intervalExcluded 2 w1288U :=
  intervalExcluded_join _ _ _ _ w1287Complete w1288Window (by decide +kernel)
theorem gap_at_least_three_w1288 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1288U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1288Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1288PrimeQ
#print axioms w1288Window
#print axioms gap_at_least_three_w1288
end Erdos287
