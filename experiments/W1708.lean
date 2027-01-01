module
public import W1707
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1708P : Nat := 8485735537
def w1708H : Nat := w1708P^359
def w1708N : Nat := 6*w1708H
def w1708Q : Nat := w1708N+1
def w1708U : Nat := 13590*(w1708N/5000)
private theorem w1708BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1708BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1708BasePrime827 : Nat.Prime 827 := by norm_num
private theorem w1708BasePrime2969 : Nat.Prime 2969 := by norm_num
private theorem w1708BasePrime9821453 : Nat.Prime 9821453 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(827,1),(2969,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1708BasePrime2 | exact w1708BasePrime827 | exact w1708BasePrime2969
  · decide +kernel
private theorem w1708BasePrime58928719 : Nat.Prime 58928719 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(9821453,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1708BasePrime2 | exact w1708BasePrime3 | exact w1708BasePrime9821453
  · decide +kernel
private theorem w1708BasePrime8485735537 : Nat.Prime 8485735537 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,2),(58928719,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1708BasePrime2 | exact w1708BasePrime3 | exact w1708BasePrime58928719
  · decide +kernel
theorem w1708PrimeP : w1708P.Prime := w1708BasePrime8485735537
theorem w1708PrimeQ : w1708Q.Prime :=
  prime_power_pocklington_fast w1708P 359 w1708Q 2 w1708PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1708Window : intervalExcluded (w1708N+1) w1708U :=
  prime_power_adjacent_window w1708P 358 w1708Q w1708N w1708U 16 2
    w1708PrimeP w1708PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1708Complete : intervalExcluded 2 w1708U :=
  intervalExcluded_join _ _ _ _ w1707Complete w1708Window (by decide +kernel)
theorem gap_at_least_three_w1708 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1708U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1708Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1708PrimeQ
#print axioms w1708Window
#print axioms gap_at_least_three_w1708
end Erdos287
