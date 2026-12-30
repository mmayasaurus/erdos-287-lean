module
public import W1334
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1335P : Nat := 707939912653
def w1335H : Nat := w1335P^295
def w1335N : Nat := 2*w1335H
def w1335Q : Nat := w1335N-1
def w1335U : Nat := 13590*(w1335Q/5000)
private theorem w1335BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1335BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1335BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1335BasePrime3671 : Nat.Prime 3671 := by norm_num
private theorem w1335BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w1335BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w1335BasePrime2295793 : Nat.Prime 2295793 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,4),(3,2),(107,1),(149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1335BasePrime2 | exact w1335BasePrime3 | exact w1335BasePrime107 | exact w1335BasePrime149
  · decide +kernel
private theorem w1335BasePrime707939912653 : Nat.Prime 707939912653 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(7,1),(3671,1),(2295793,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1335BasePrime2 | exact w1335BasePrime3 | exact w1335BasePrime7 | exact w1335BasePrime3671 | exact w1335BasePrime2295793
  · decide +kernel
theorem w1335PrimeP : w1335P.Prime := w1335BasePrime707939912653
theorem w1335PrimeQ : w1335Q.Prime :=
  companion_pair_pocklington w1335P 295 w1335Q w1335N 3 11615 w1335PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1335Window : intervalExcluded (w1335Q+1) w1335U :=
  prime_power_adjacent_window_both w1335Q 0 w1335P 294 w1335Q w1335U 2 5
    w1335PrimeQ w1335PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1335Complete : intervalExcluded 2 w1335U :=
  intervalExcluded_join _ _ _ _ w1334Complete w1335Window (by decide +kernel)
theorem gap_at_least_three_w1335 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1335U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1335Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1335PrimeQ
#print axioms w1335Window
#print axioms gap_at_least_three_w1335
end Erdos287
