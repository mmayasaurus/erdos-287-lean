module
public import W482
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w483P : Nat := 3922503916139
def w483H : Nat := w483P^265
def w483N : Nat := 6*w483H
def w483Q : Nat := w483N-1
def w483U : Nat := 13590*(w483Q/5000)
private theorem w483BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w483BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w483BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w483BasePrime7951 : Nat.Prime 7951 := by norm_num
private theorem w483BasePrime107621 : Nat.Prime 107621 := by norm_num
private theorem w483BasePrime1711389143 : Nat.Prime 1711389143 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7951,1),(107621,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w483BasePrime2 | exact w483BasePrime7951 | exact w483BasePrime107621
  · decide +kernel
private theorem w483BasePrime10268334859 : Nat.Prime 10268334859 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(1711389143,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w483BasePrime2 | exact w483BasePrime3 | exact w483BasePrime1711389143
  · decide +kernel
private theorem w483BasePrime3922503916139 : Nat.Prime 3922503916139 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(191,1),(10268334859,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w483BasePrime2 | exact w483BasePrime191 | exact w483BasePrime10268334859
  · decide +kernel
theorem w483PrimeP : w483P.Prime := w483BasePrime3922503916139
theorem w483PrimeQ : w483Q.Prime :=
  companion_pair_pocklington w483P 265 w483Q w483N 3 11090 w483PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w483Window : intervalExcluded (w483Q+1) w483U :=
  prime_power_adjacent_window_both w483Q 0 w483P 264 w483Q w483U 2 16
    w483PrimeQ w483PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w483Complete : intervalExcluded 2 w483U :=
  intervalExcluded_join _ _ _ _ w482Complete w483Window (by decide +kernel)
theorem gap_at_least_three_w483 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w483U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w483Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w483PrimeQ
#print axioms w483Window
#print axioms gap_at_least_three_w483
end Erdos287
