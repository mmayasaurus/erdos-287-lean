module
public import W1540
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1541P : Nat := 393127607
def w1541H : Nat := w1541P^411
def w1541N : Nat := 4*w1541H
def w1541Q : Nat := w1541N-1
def w1541U : Nat := 13590*(w1541Q/5000)
private theorem w1541BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1541BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1541BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1541BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1541BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1541BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1541BasePrime3708751 : Nat.Prime 3708751 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(5,4),(23,1),(43,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1541BasePrime2 | exact w1541BasePrime3 | exact w1541BasePrime5 | exact w1541BasePrime23 | exact w1541BasePrime43
  · decide +kernel
private theorem w1541BasePrime393127607 : Nat.Prime 393127607 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(53,1),(3708751,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1541BasePrime2 | exact w1541BasePrime53 | exact w1541BasePrime3708751
  · decide +kernel
theorem w1541PrimeP : w1541P.Prime := w1541BasePrime393127607
theorem w1541PrimeQ : w1541Q.Prime :=
  companion_pair_pocklington w1541P 411 w1541Q w1541N 4 11738 w1541PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1541Window : intervalExcluded (w1541Q+1) w1541U :=
  prime_power_adjacent_window_both w1541Q 0 w1541P 410 w1541Q w1541U 2 10
    w1541PrimeQ w1541PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1541Complete : intervalExcluded 2 w1541U :=
  intervalExcluded_join _ _ _ _ w1540Complete w1541Window (by decide +kernel)
theorem gap_at_least_three_w1541 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1541U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1541Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1541PrimeQ
#print axioms w1541Window
#print axioms gap_at_least_three_w1541
end Erdos287
