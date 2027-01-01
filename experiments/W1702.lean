module
public import W1701
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1702P : Nat := 3891558130637
def w1702H : Nat := w1702P^283
def w1702N : Nat := 10*w1702H
def w1702Q : Nat := w1702N-1
def w1702U : Nat := 13590*(w1702Q/5000)
private theorem w1702BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1702BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1702BasePrime8443 : Nat.Prime 8443 := by norm_num
private theorem w1702BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1702BasePrime73771 : Nat.Prime 73771 := by norm_num
private theorem w1702BasePrime10475483 : Nat.Prime 10475483 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(71,1),(73771,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1702BasePrime2 | exact w1702BasePrime71 | exact w1702BasePrime73771
  · decide +kernel
private theorem w1702BasePrime3891558130637 : Nat.Prime 3891558130637 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,1),(8443,1),(10475483,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1702BasePrime2 | exact w1702BasePrime11 | exact w1702BasePrime8443 | exact w1702BasePrime10475483
  · decide +kernel
theorem w1702PrimeP : w1702P.Prime := w1702BasePrime3891558130637
theorem w1702PrimeQ : w1702Q.Prime :=
  companion_pair_pocklington w1702P 283 w1702Q w1702N 5 11841 w1702PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1702Window : intervalExcluded (w1702Q+1) w1702U :=
  prime_power_adjacent_window_both w1702Q 0 w1702P 282 w1702Q w1702U 2 27
    w1702PrimeQ w1702PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1702Complete : intervalExcluded 2 w1702U :=
  intervalExcluded_join _ _ _ _ w1701Complete w1702Window (by decide +kernel)
theorem gap_at_least_three_w1702 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1702U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1702Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1702PrimeQ
#print axioms w1702Window
#print axioms gap_at_least_three_w1702
end Erdos287
