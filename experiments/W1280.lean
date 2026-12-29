module
public import W1279
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1280P : Nat := 174481039
def w1280H : Nat := w1280P^423
def w1280N : Nat := 2*w1280H
def w1280Q : Nat := w1280N-1
def w1280U : Nat := 13590*(w1280Q/5000)
private theorem w1280BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1280BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1280BasePrime263 : Nat.Prime 263 := by norm_num
private theorem w1280BasePrime36857 : Nat.Prime 36857 := by norm_num
private theorem w1280BasePrime174481039 : Nat.Prime 174481039 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=15) (factorization:=[(2,1),(3,2),(263,1),(36857,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1280BasePrime2 | exact w1280BasePrime3 | exact w1280BasePrime263 | exact w1280BasePrime36857
  · decide +kernel
theorem w1280PrimeP : w1280P.Prime := w1280BasePrime174481039
theorem w1280PrimeQ : w1280Q.Prime :=
  companion_pair_pocklington w1280P 423 w1280Q w1280N 3 11584 w1280PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1280Window : intervalExcluded (w1280Q+1) w1280U :=
  prime_power_adjacent_window_both w1280Q 0 w1280P 422 w1280Q w1280U 2 5
    w1280PrimeQ w1280PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1280Complete : intervalExcluded 2 w1280U :=
  intervalExcluded_join _ _ _ _ w1279Complete w1280Window (by decide +kernel)
theorem gap_at_least_three_w1280 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1280U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1280Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1280PrimeQ
#print axioms w1280Window
#print axioms gap_at_least_three_w1280
end Erdos287
