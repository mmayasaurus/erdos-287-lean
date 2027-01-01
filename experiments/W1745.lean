module
public import W1744
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1745P : Nat := 30820103
def w1745H : Nat := w1745P^477
def w1745N : Nat := 6*w1745H
def w1745Q : Nat := w1745N+1
def w1745U : Nat := 13590*(w1745N/5000)
private theorem w1745BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1745BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1745BasePrime311 : Nat.Prime 311 := by norm_num
private theorem w1745BasePrime991 : Nat.Prime 991 := by norm_num
private theorem w1745BasePrime15410051 : Nat.Prime 15410051 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,2),(311,1),(991,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1745BasePrime2 | exact w1745BasePrime5 | exact w1745BasePrime311 | exact w1745BasePrime991
  · decide +kernel
private theorem w1745BasePrime30820103 : Nat.Prime 30820103 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(15410051,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1745BasePrime2 | exact w1745BasePrime15410051
  · decide +kernel
theorem w1745PrimeP : w1745P.Prime := w1745BasePrime30820103
theorem w1745PrimeQ : w1745Q.Prime :=
  prime_power_pocklington_fast w1745P 477 w1745Q 2 w1745PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1745Window : intervalExcluded (w1745N+1) w1745U :=
  prime_power_adjacent_window w1745P 476 w1745Q w1745N w1745U 16 2
    w1745PrimeP w1745PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1745Complete : intervalExcluded 2 w1745U :=
  intervalExcluded_join _ _ _ _ w1744Complete w1745Window (by decide +kernel)
theorem gap_at_least_three_w1745 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1745U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1745Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1745PrimeQ
#print axioms w1745Window
#print axioms gap_at_least_three_w1745
end Erdos287
