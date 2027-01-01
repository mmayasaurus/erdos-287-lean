module
public import W1579
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1580P : Nat := 18597379
def w1580H : Nat := w1580P^487
def w1580N : Nat := 2*w1580H
def w1580Q : Nat := w1580N-1
def w1580U : Nat := 13590*(w1580Q/5000)
private theorem w1580BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1580BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1580BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w1580BasePrime12203 : Nat.Prime 12203 := by norm_num
private theorem w1580BasePrime3099563 : Nat.Prime 3099563 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(127,1),(12203,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1580BasePrime2 | exact w1580BasePrime127 | exact w1580BasePrime12203
  · decide +kernel
private theorem w1580BasePrime18597379 : Nat.Prime 18597379 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(3099563,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1580BasePrime2 | exact w1580BasePrime3 | exact w1580BasePrime3099563
  · decide +kernel
theorem w1580PrimeP : w1580P.Prime := w1580BasePrime18597379
theorem w1580PrimeQ : w1580Q.Prime :=
  companion_pair_pocklington w1580P 487 w1580Q w1580N 3 11763 w1580PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1580Window : intervalExcluded (w1580Q+1) w1580U :=
  prime_power_adjacent_window_both w1580Q 0 w1580P 486 w1580Q w1580U 2 5
    w1580PrimeQ w1580PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1580Complete : intervalExcluded 2 w1580U :=
  intervalExcluded_join _ _ _ _ w1579Complete w1580Window (by decide +kernel)
theorem gap_at_least_three_w1580 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1580U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1580Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1580PrimeQ
#print axioms w1580Window
#print axioms gap_at_least_three_w1580
end Erdos287
