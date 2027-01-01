module
public import W1684
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1685P : Nat := 3127329089
def w1685H : Nat := w1685P^375
def w1685N : Nat := 2*w1685H
def w1685Q : Nat := w1685N+1
def w1685U : Nat := 13590*(w1685N/5000)
private theorem w1685BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1685BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1685BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1685BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1685BasePrime8243 : Nat.Prime 8243 := by norm_num
private theorem w1685BasePrime3758809 : Nat.Prime 3758809 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(19,1),(8243,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1685BasePrime2 | exact w1685BasePrime3 | exact w1685BasePrime19 | exact w1685BasePrime8243
  · decide +kernel
private theorem w1685BasePrime3127329089 : Nat.Prime 3127329089 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,6),(13,1),(3758809,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1685BasePrime2 | exact w1685BasePrime13 | exact w1685BasePrime3758809
  · decide +kernel
theorem w1685PrimeP : w1685P.Prime := w1685BasePrime3127329089
theorem w1685PrimeQ : w1685Q.Prime :=
  prime_power_pocklington_fast w1685P 375 w1685Q 2 w1685PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1685Window : intervalExcluded (w1685N+1) w1685U :=
  prime_power_adjacent_window w1685P 374 w1685Q w1685N w1685U 5 2
    w1685PrimeP w1685PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1685Complete : intervalExcluded 2 w1685U :=
  intervalExcluded_join _ _ _ _ w1684Complete w1685Window (by decide +kernel)
theorem gap_at_least_three_w1685 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1685U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1685Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1685PrimeQ
#print axioms w1685Window
#print axioms gap_at_least_three_w1685
end Erdos287
