module
public import W1130
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1131P : Nat := 872400329
def w1131H : Nat := w1131P^387
def w1131N : Nat := 2*w1131H
def w1131Q : Nat := w1131N+1
def w1131U : Nat := 13590*(w1131N/5000)
private theorem w1131BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1131BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1131BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1131BasePrime22531 : Nat.Prime 22531 := by norm_num
private theorem w1131BasePrime109050041 : Nat.Prime 109050041 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(11,2),(22531,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1131BasePrime2 | exact w1131BasePrime5 | exact w1131BasePrime11 | exact w1131BasePrime22531
  · decide +kernel
private theorem w1131BasePrime872400329 : Nat.Prime 872400329 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(109050041,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1131BasePrime2 | exact w1131BasePrime109050041
  · decide +kernel
theorem w1131PrimeP : w1131P.Prime := w1131BasePrime872400329
theorem w1131PrimeQ : w1131Q.Prime :=
  prime_power_pocklington_fast w1131P 387 w1131Q 2 w1131PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1131Window : intervalExcluded (w1131N+1) w1131U :=
  prime_power_adjacent_window w1131P 386 w1131Q w1131N w1131U 5 2
    w1131PrimeP w1131PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1131Complete : intervalExcluded 2 w1131U :=
  intervalExcluded_join _ _ _ _ w1130Complete w1131Window (by decide +kernel)
theorem gap_at_least_three_w1131 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1131U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1131Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1131PrimeQ
#print axioms w1131Window
#print axioms gap_at_least_three_w1131
end Erdos287
