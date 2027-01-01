module
public import W1536
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1537P : Nat := 101667287
def w1537H : Nat := w1537P^441
def w1537N : Nat := 6*w1537H
def w1537Q : Nat := w1537N-1
def w1537U : Nat := 13590*(w1537Q/5000)
private theorem w1537BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1537BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1537BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1537BasePrime62603 : Nat.Prime 62603 := by norm_num
private theorem w1537BasePrime7261949 : Nat.Prime 7261949 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(29,1),(62603,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1537BasePrime2 | exact w1537BasePrime29 | exact w1537BasePrime62603
  · decide +kernel
private theorem w1537BasePrime101667287 : Nat.Prime 101667287 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(7261949,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1537BasePrime2 | exact w1537BasePrime7 | exact w1537BasePrime7261949
  · decide +kernel
theorem w1537PrimeP : w1537P.Prime := w1537BasePrime101667287
theorem w1537PrimeQ : w1537Q.Prime :=
  companion_pair_pocklington w1537P 441 w1537Q w1537N 4 11734 w1537PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1537Window : intervalExcluded (w1537Q+1) w1537U :=
  prime_power_adjacent_window_both w1537Q 0 w1537P 440 w1537Q w1537U 2 16
    w1537PrimeQ w1537PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1537Complete : intervalExcluded 2 w1537U :=
  intervalExcluded_join _ _ _ _ w1536Complete w1537Window (by decide +kernel)
theorem gap_at_least_three_w1537 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1537U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1537Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1537PrimeQ
#print axioms w1537Window
#print axioms gap_at_least_three_w1537
end Erdos287
