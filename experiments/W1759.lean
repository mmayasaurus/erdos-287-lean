module
public import W1758
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1759P : Nat := 91338791
def w1759H : Nat := w1759P^449
def w1759N : Nat := 4*w1759H
def w1759Q : Nat := w1759N-1
def w1759U : Nat := 13590*(w1759Q/5000)
private theorem w1759BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1759BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1759BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1759BasePrime537287 : Nat.Prime 537287 := by norm_num
private theorem w1759BasePrime91338791 : Nat.Prime 91338791 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(5,1),(17,1),(537287,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1759BasePrime2 | exact w1759BasePrime5 | exact w1759BasePrime17 | exact w1759BasePrime537287
  · decide +kernel
theorem w1759PrimeP : w1759P.Prime := w1759BasePrime91338791
theorem w1759PrimeQ : w1759Q.Prime :=
  companion_pair_pocklington w1759P 449 w1759Q w1759N 3 11877 w1759PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1759Window : intervalExcluded (w1759Q+1) w1759U :=
  prime_power_adjacent_window_both w1759Q 0 w1759P 448 w1759Q w1759U 2 10
    w1759PrimeQ w1759PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1759Complete : intervalExcluded 2 w1759U :=
  intervalExcluded_join _ _ _ _ w1758Complete w1759Window (by decide +kernel)
theorem gap_at_least_three_w1759 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1759U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1759Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1759PrimeQ
#print axioms w1759Window
#print axioms gap_at_least_three_w1759
end Erdos287
