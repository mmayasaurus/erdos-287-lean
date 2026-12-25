module
public import W505
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w506P : Nat := 20389463
def w506H : Nat := w506P^457
def w506N : Nat := 4*w506H
def w506Q : Nat := w506N-1
def w506U : Nat := 13590*(w506Q/5000)
private theorem w506BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w506BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w506BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w506BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w506BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w506BasePrime659 : Nat.Prime 659 := by norm_num
private theorem w506BasePrime10194731 : Nat.Prime 10194731 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(7,1),(13,1),(17,1),(659,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w506BasePrime2 | exact w506BasePrime5 | exact w506BasePrime7 | exact w506BasePrime13 | exact w506BasePrime17 | exact w506BasePrime659
  · decide +kernel
private theorem w506BasePrime20389463 : Nat.Prime 20389463 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(10194731,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w506BasePrime2 | exact w506BasePrime10194731
  · decide +kernel
theorem w506PrimeP : w506P.Prime := w506BasePrime20389463
theorem w506PrimeQ : w506Q.Prime :=
  companion_pair_pocklington w506P 457 w506Q w506N 4 11100 w506PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w506Window : intervalExcluded (w506Q+1) w506U :=
  prime_power_adjacent_window_both w506Q 0 w506P 456 w506Q w506U 2 10
    w506PrimeQ w506PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w506Complete : intervalExcluded 2 w506U :=
  intervalExcluded_join _ _ _ _ w505Complete w506Window (by decide +kernel)
theorem gap_at_least_three_w506 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w506U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w506Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w506PrimeQ
#print axioms w506Window
#print axioms gap_at_least_three_w506
end Erdos287
