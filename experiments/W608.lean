module
public import W607
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w608P : Nat := 741741151817
def w608H : Nat := w608P^283
def w608N : Nat := 4*w608H
def w608Q : Nat := w608N-1
def w608U : Nat := 13590*(w608Q/5000)
private theorem w608BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w608BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w608BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w608BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w608BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w608BasePrime263621 : Nat.Prime 263621 := by norm_num
private theorem w608BasePrime3163453 : Nat.Prime 3163453 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(263621,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w608BasePrime2 | exact w608BasePrime3 | exact w608BasePrime263621
  · decide +kernel
private theorem w608BasePrime741741151817 : Nat.Prime 741741151817 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,3),(7,1),(53,1),(79,1),(3163453,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w608BasePrime2 | exact w608BasePrime7 | exact w608BasePrime53 | exact w608BasePrime79 | exact w608BasePrime3163453
  · decide +kernel
theorem w608PrimeP : w608P.Prime := w608BasePrime741741151817
theorem w608PrimeQ : w608Q.Prime :=
  companion_pair_pocklington w608P 283 w608Q w608N 4 11163 w608PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w608Window : intervalExcluded (w608Q+1) w608U :=
  prime_power_adjacent_window_both w608Q 0 w608P 282 w608Q w608U 2 10
    w608PrimeQ w608PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w608Complete : intervalExcluded 2 w608U :=
  intervalExcluded_join _ _ _ _ w607Complete w608Window (by decide +kernel)
theorem gap_at_least_three_w608 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w608U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w608Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w608PrimeQ
#print axioms w608Window
#print axioms gap_at_least_three_w608
end Erdos287
