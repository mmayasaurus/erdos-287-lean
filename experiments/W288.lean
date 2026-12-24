module
public import W287
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w288P : Nat := 3900499
def w288H : Nat := w288P^501
def w288N : Nat := 2*w288H
def w288Q : Nat := w288N-1
def w288U : Nat := 13590*(w288Q/5000)
private theorem w288BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w288BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w288BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w288BasePrime13267 : Nat.Prime 13267 := by norm_num
private theorem w288BasePrime3900499 : Nat.Prime 3900499 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(7,2),(13267,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w288BasePrime2 | exact w288BasePrime3 | exact w288BasePrime7 | exact w288BasePrime13267
  · decide +kernel
theorem w288PrimeP : w288P.Prime := w288BasePrime3900499
theorem w288PrimeQ : w288Q.Prime :=
  companion_pair_pocklington w288P 501 w288Q w288N 3 10972 w288PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w288Window : intervalExcluded (w288Q+1) w288U :=
  prime_power_adjacent_window_both w288Q 0 w288P 500 w288Q w288U 2 5
    w288PrimeQ w288PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w288Complete : intervalExcluded 2 w288U :=
  intervalExcluded_join _ _ _ _ w287Complete w288Window (by decide +kernel)
theorem gap_at_least_three_w288 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w288U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w288Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w288PrimeQ
#print axioms w288Window
#print axioms gap_at_least_three_w288
end Erdos287
