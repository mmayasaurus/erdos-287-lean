module
public import W479
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w480P : Nat := 55246187
def w480H : Nat := w480P^431
def w480N : Nat := 4*w480H
def w480Q : Nat := w480N-1
def w480U : Nat := 13590*(w480Q/5000)
private theorem w480BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w480BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w480BasePrime726923 : Nat.Prime 726923 := by norm_num
private theorem w480BasePrime1453847 : Nat.Prime 1453847 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(726923,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w480BasePrime2 | exact w480BasePrime726923
  · decide +kernel
private theorem w480BasePrime55246187 : Nat.Prime 55246187 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(19,1),(1453847,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w480BasePrime2 | exact w480BasePrime19 | exact w480BasePrime1453847
  · decide +kernel
theorem w480PrimeP : w480P.Prime := w480BasePrime55246187
theorem w480PrimeQ : w480Q.Prime :=
  companion_pair_pocklington w480P 431 w480Q w480N 4 11089 w480PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w480Window : intervalExcluded (w480Q+1) w480U :=
  prime_power_adjacent_window_both w480Q 0 w480P 430 w480Q w480U 2 10
    w480PrimeQ w480PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w480Complete : intervalExcluded 2 w480U :=
  intervalExcluded_join _ _ _ _ w479Complete w480Window (by decide +kernel)
theorem gap_at_least_three_w480 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w480U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w480Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w480PrimeQ
#print axioms w480Window
#print axioms gap_at_least_three_w480
end Erdos287
