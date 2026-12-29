module
public import W1211
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1212P : Nat := 143250103
def w1212H : Nat := w1212P^426
def w1212N : Nat := 4*w1212H
def w1212Q : Nat := w1212N+1
def w1212U : Nat := 13590*(w1212N/5000)
private theorem w1212BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1212BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1212BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w1212BasePrime74377 : Nat.Prime 74377 := by norm_num
private theorem w1212BasePrime143250103 : Nat.Prime 143250103 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,2),(107,1),(74377,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1212BasePrime2 | exact w1212BasePrime3 | exact w1212BasePrime107 | exact w1212BasePrime74377
  · decide +kernel
theorem w1212PrimeP : w1212P.Prime := w1212BasePrime143250103
theorem w1212PrimeQ : w1212Q.Prime :=
  prime_power_pocklington_fast w1212P 426 w1212Q 2 w1212PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1212Window : intervalExcluded (w1212N+1) w1212U :=
  prime_power_adjacent_window w1212P 425 w1212Q w1212N w1212U 10 2
    w1212PrimeP w1212PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1212Complete : intervalExcluded 2 w1212U :=
  intervalExcluded_join _ _ _ _ w1211Complete w1212Window (by decide +kernel)
theorem gap_at_least_three_w1212 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1212U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1212Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1212PrimeQ
#print axioms w1212Window
#print axioms gap_at_least_three_w1212
end Erdos287
