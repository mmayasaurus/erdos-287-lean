module
public import W1085
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1086P : Nat := 2612668545581
def w1086H : Nat := w1086P^278
def w1086N : Nat := 2*w1086H
def w1086Q : Nat := w1086N-1
def w1086U : Nat := 13590*(w1086Q/5000)
private theorem w1086BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1086BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1086BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1086BasePrime1699 : Nat.Prime 1699 := by norm_num
private theorem w1086BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1086BasePrime87973 : Nat.Prime 87973 := by norm_num
private theorem w1086BasePrime4046759 : Nat.Prime 4046759 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(23,1),(87973,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1086BasePrime2 | exact w1086BasePrime23 | exact w1086BasePrime87973
  · decide +kernel
private theorem w1086BasePrime2612668545581 : Nat.Prime 2612668545581 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(19,1),(1699,1),(4046759,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1086BasePrime2 | exact w1086BasePrime5 | exact w1086BasePrime19 | exact w1086BasePrime1699 | exact w1086BasePrime4046759
  · decide +kernel
theorem w1086PrimeP : w1086P.Prime := w1086BasePrime2612668545581
theorem w1086PrimeQ : w1086Q.Prime :=
  companion_pair_pocklington w1086P 278 w1086Q w1086N 5 11470 w1086PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1086Window : intervalExcluded (w1086Q+1) w1086U :=
  prime_power_adjacent_window_both w1086Q 0 w1086P 277 w1086Q w1086U 2 5
    w1086PrimeQ w1086PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1086Complete : intervalExcluded 2 w1086U :=
  intervalExcluded_join _ _ _ _ w1085Complete w1086Window (by decide +kernel)
theorem gap_at_least_three_w1086 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1086U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1086Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1086PrimeQ
#print axioms w1086Window
#print axioms gap_at_least_three_w1086
end Erdos287
