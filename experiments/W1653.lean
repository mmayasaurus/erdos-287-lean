module
public import W1652
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1653P : Nat := 208551970741
def w1653H : Nat := w1653P^314
def w1653N : Nat := 8*w1653H
def w1653Q : Nat := w1653N-1
def w1653U : Nat := 13590*(w1653Q/5000)
private theorem w1653BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1653BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1653BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1653BasePrime173 : Nat.Prime 173 := by norm_num
private theorem w1653BasePrime313933 : Nat.Prime 313933 := by norm_num
private theorem w1653BasePrime1737933089 : Nat.Prime 1737933089 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(173,1),(313933,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1653BasePrime2 | exact w1653BasePrime173 | exact w1653BasePrime313933
  · decide +kernel
private theorem w1653BasePrime3475866179 : Nat.Prime 3475866179 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(1737933089,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1653BasePrime2 | exact w1653BasePrime1737933089
  · decide +kernel
private theorem w1653BasePrime208551970741 : Nat.Prime 208551970741 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=18) (factorization:=[(2,2),(3,1),(5,1),(3475866179,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1653BasePrime2 | exact w1653BasePrime3 | exact w1653BasePrime5 | exact w1653BasePrime3475866179
  · decide +kernel
theorem w1653PrimeP : w1653P.Prime := w1653BasePrime208551970741
theorem w1653PrimeQ : w1653Q.Prime :=
  companion_pair_pocklington w1653P 314 w1653Q w1653N 3 11811 w1653PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1653Window : intervalExcluded (w1653Q+1) w1653U :=
  prime_power_adjacent_window_both w1653Q 0 w1653P 313 w1653Q w1653U 2 21
    w1653PrimeQ w1653PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1653Complete : intervalExcluded 2 w1653U :=
  intervalExcluded_join _ _ _ _ w1652Complete w1653Window (by decide +kernel)
theorem gap_at_least_three_w1653 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1653U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1653Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1653PrimeQ
#print axioms w1653Window
#print axioms gap_at_least_three_w1653
end Erdos287
