module
public import W1521
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1522P : Nat := 53176593277
def w1522H : Nat := w1522P^329
def w1522N : Nat := 2*w1522H
def w1522Q : Nat := w1522N-1
def w1522U : Nat := 13590*(w1522Q/5000)
private theorem w1522BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1522BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1522BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1522BasePrime227 : Nat.Prime 227 := by norm_num
private theorem w1522BasePrime383 : Nat.Prime 383 := by norm_num
private theorem w1522BasePrime1699 : Nat.Prime 1699 := by norm_num
private theorem w1522BasePrime1477127591 : Nat.Prime 1477127591 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(227,1),(383,1),(1699,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1522BasePrime2 | exact w1522BasePrime5 | exact w1522BasePrime227 | exact w1522BasePrime383 | exact w1522BasePrime1699
  · decide +kernel
private theorem w1522BasePrime53176593277 : Nat.Prime 53176593277 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(1477127591,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1522BasePrime2 | exact w1522BasePrime3 | exact w1522BasePrime1477127591
  · decide +kernel
theorem w1522PrimeP : w1522P.Prime := w1522BasePrime53176593277
theorem w1522PrimeQ : w1522Q.Prime :=
  companion_pair_pocklington w1522P 329 w1522Q w1522N 3 11725 w1522PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1522Window : intervalExcluded (w1522Q+1) w1522U :=
  prime_power_adjacent_window_both w1522Q 0 w1522P 328 w1522Q w1522U 2 5
    w1522PrimeQ w1522PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1522Complete : intervalExcluded 2 w1522U :=
  intervalExcluded_join _ _ _ _ w1521Complete w1522Window (by decide +kernel)
theorem gap_at_least_three_w1522 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1522U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1522Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1522PrimeQ
#print axioms w1522Window
#print axioms gap_at_least_three_w1522
end Erdos287
