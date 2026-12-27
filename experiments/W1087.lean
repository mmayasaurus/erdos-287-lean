module
public import W1086
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1087P : Nat := 9725033
def w1087H : Nat := w1087P^494
def w1087N : Nat := 4*w1087H
def w1087Q : Nat := w1087N+1
def w1087U : Nat := 13590*(w1087N/5000)
private theorem w1087BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1087BasePrime303907 : Nat.Prime 303907 := by norm_num
private theorem w1087BasePrime1215629 : Nat.Prime 1215629 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(303907,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1087BasePrime2 | exact w1087BasePrime303907
  · decide +kernel
private theorem w1087BasePrime9725033 : Nat.Prime 9725033 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(1215629,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1087BasePrime2 | exact w1087BasePrime1215629
  · decide +kernel
theorem w1087PrimeP : w1087P.Prime := w1087BasePrime9725033
theorem w1087PrimeQ : w1087Q.Prime :=
  prime_power_pocklington_fast w1087P 494 w1087Q 2 w1087PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1087Window : intervalExcluded (w1087N+1) w1087U :=
  prime_power_adjacent_window w1087P 493 w1087Q w1087N w1087U 10 2
    w1087PrimeP w1087PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1087Complete : intervalExcluded 2 w1087U :=
  intervalExcluded_join _ _ _ _ w1086Complete w1087Window (by decide +kernel)
theorem gap_at_least_three_w1087 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1087U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1087Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1087PrimeQ
#print axioms w1087Window
#print axioms gap_at_least_three_w1087
end Erdos287
