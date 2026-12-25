module
public import W603
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w604P : Nat := 121249357189
def w604H : Nat := w604P^303
def w604N : Nat := 6*w604H
def w604Q : Nat := w604N-1
def w604U : Nat := 13590*(w604Q/5000)
private theorem w604BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w604BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w604BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w604BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w604BasePrime375227 : Nat.Prime 375227 := by norm_num
private theorem w604BasePrime24764983 : Nat.Prime 24764983 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(11,1),(375227,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w604BasePrime2 | exact w604BasePrime3 | exact w604BasePrime11 | exact w604BasePrime375227
  · decide +kernel
private theorem w604BasePrime297179797 : Nat.Prime 297179797 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(24764983,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w604BasePrime2 | exact w604BasePrime3 | exact w604BasePrime24764983
  · decide +kernel
private theorem w604BasePrime10104113099 : Nat.Prime 10104113099 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,1),(297179797,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w604BasePrime2 | exact w604BasePrime17 | exact w604BasePrime297179797
  · decide +kernel
private theorem w604BasePrime121249357189 : Nat.Prime 121249357189 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(10104113099,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w604BasePrime2 | exact w604BasePrime3 | exact w604BasePrime10104113099
  · decide +kernel
theorem w604PrimeP : w604P.Prime := w604BasePrime121249357189
theorem w604PrimeQ : w604Q.Prime :=
  companion_pair_pocklington w604P 303 w604Q w604N 3 11160 w604PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w604Window : intervalExcluded (w604Q+1) w604U :=
  prime_power_adjacent_window_both w604Q 0 w604P 302 w604Q w604U 2 16
    w604PrimeQ w604PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w604Complete : intervalExcluded 2 w604U :=
  intervalExcluded_join _ _ _ _ w603Complete w604Window (by decide +kernel)
theorem gap_at_least_three_w604 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w604U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w604Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w604PrimeQ
#print axioms w604Window
#print axioms gap_at_least_three_w604
end Erdos287
