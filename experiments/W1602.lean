module
public import W1601
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1602P : Nat := 43550027
def w1602H : Nat := w1602P^464
def w1602N : Nat := 2*w1602H
def w1602Q : Nat := w1602N-1
def w1602U : Nat := 13590*(w1602Q/5000)
private theorem w1602BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1602BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1602BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1602BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1602BasePrime1675001 : Nat.Prime 1675001 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,5),(67,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1602BasePrime2 | exact w1602BasePrime5 | exact w1602BasePrime67
  · decide +kernel
private theorem w1602BasePrime43550027 : Nat.Prime 43550027 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,1),(1675001,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1602BasePrime2 | exact w1602BasePrime13 | exact w1602BasePrime1675001
  · decide +kernel
theorem w1602PrimeP : w1602P.Prime := w1602BasePrime43550027
theorem w1602PrimeQ : w1602Q.Prime :=
  companion_pair_pocklington w1602P 464 w1602Q w1602N 5 11777 w1602PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1602Window : intervalExcluded (w1602Q+1) w1602U :=
  prime_power_adjacent_window_both w1602Q 0 w1602P 463 w1602Q w1602U 2 5
    w1602PrimeQ w1602PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1602Complete : intervalExcluded 2 w1602U :=
  intervalExcluded_join _ _ _ _ w1601Complete w1602Window (by decide +kernel)
theorem gap_at_least_three_w1602 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1602U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1602Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1602PrimeQ
#print axioms w1602Window
#print axioms gap_at_least_three_w1602
end Erdos287
