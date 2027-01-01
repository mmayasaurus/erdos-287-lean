module
public import W1688
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1689P : Nat := 330674387
def w1689H : Nat := w1689P^418
def w1689N : Nat := 4*w1689H
def w1689Q : Nat := w1689N+1
def w1689U : Nat := 13590*(w1689N/5000)
private theorem w1689BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1689BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1689BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1689BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w1689BasePrime4861 : Nat.Prime 4861 := by norm_num
private theorem w1689BasePrime330674387 : Nat.Prime 330674387 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(43,1),(113,1),(4861,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1689BasePrime2 | exact w1689BasePrime7 | exact w1689BasePrime43 | exact w1689BasePrime113 | exact w1689BasePrime4861
  · decide +kernel
theorem w1689PrimeP : w1689P.Prime := w1689BasePrime330674387
theorem w1689PrimeQ : w1689Q.Prime :=
  prime_power_pocklington_fast w1689P 418 w1689Q 2 w1689PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1689Window : intervalExcluded (w1689N+1) w1689U :=
  prime_power_adjacent_window w1689P 417 w1689Q w1689N w1689U 10 2
    w1689PrimeP w1689PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1689Complete : intervalExcluded 2 w1689U :=
  intervalExcluded_join _ _ _ _ w1688Complete w1689Window (by decide +kernel)
theorem gap_at_least_three_w1689 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1689U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1689Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1689PrimeQ
#print axioms w1689Window
#print axioms gap_at_least_three_w1689
end Erdos287
