module
public import W1300
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1301P : Nat := 14652439471199
def w1301H : Nat := w1301P^265
def w1301N : Nat := 8*w1301H
def w1301Q : Nat := w1301N+1
def w1301U : Nat := 13590*(w1301N/5000)
private theorem w1301BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1301BasePrime474541 : Nat.Prime 474541 := by norm_num
private theorem w1301BasePrime397 : Nat.Prime 397 := by norm_num
private theorem w1301BasePrime4861 : Nat.Prime 4861 := by norm_num
private theorem w1301BasePrime7719269 : Nat.Prime 7719269 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(397,1),(4861,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1301BasePrime2 | exact w1301BasePrime397 | exact w1301BasePrime4861
  · decide +kernel
private theorem w1301BasePrime15438539 : Nat.Prime 15438539 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7719269,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1301BasePrime2 | exact w1301BasePrime7719269
  · decide +kernel
private theorem w1301BasePrime14652439471199 : Nat.Prime 14652439471199 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,1),(474541,1),(15438539,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1301BasePrime2 | exact w1301BasePrime474541 | exact w1301BasePrime15438539
  · decide +kernel
theorem w1301PrimeP : w1301P.Prime := w1301BasePrime14652439471199
theorem w1301PrimeQ : w1301Q.Prime :=
  prime_power_pocklington_fast w1301P 265 w1301Q 2 w1301PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1301Window : intervalExcluded (w1301N+1) w1301U :=
  prime_power_adjacent_window w1301P 264 w1301Q w1301N w1301U 21 2
    w1301PrimeP w1301PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1301Complete : intervalExcluded 2 w1301U :=
  intervalExcluded_join _ _ _ _ w1300Complete w1301Window (by decide +kernel)
theorem gap_at_least_three_w1301 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1301U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1301Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1301PrimeQ
#print axioms w1301Window
#print axioms gap_at_least_three_w1301
end Erdos287
