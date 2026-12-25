module
public import W435
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w436P : Nat := 8944489
def w436H : Nat := w436P^479
def w436N : Nat := 4*w436H
def w436Q : Nat := w436N+1
def w436U : Nat := 13590*(w436N/5000)
private theorem w436BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w436BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w436BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w436BasePrime17747 : Nat.Prime 17747 := by norm_num
private theorem w436BasePrime8944489 : Nat.Prime 8944489 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,3),(3,2),(7,1),(17747,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w436BasePrime2 | exact w436BasePrime3 | exact w436BasePrime7 | exact w436BasePrime17747
  · decide +kernel
theorem w436PrimeP : w436P.Prime := w436BasePrime8944489
theorem w436PrimeQ : w436Q.Prime :=
  prime_power_pocklington_fast w436P 479 w436Q 2 w436PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w436Window : intervalExcluded (w436N+1) w436U :=
  prime_power_adjacent_window w436P 478 w436Q w436N w436U 10 2
    w436PrimeP w436PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w436Complete : intervalExcluded 2 w436U :=
  intervalExcluded_join _ _ _ _ w435Complete w436Window (by decide +kernel)
theorem gap_at_least_three_w436 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w436U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w436Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w436PrimeQ
#print axioms w436Window
#print axioms gap_at_least_three_w436
end Erdos287
