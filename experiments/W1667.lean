module
public import W1666
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1667P : Nat := 21571727
def w1667H : Nat := w1667P^485
def w1667N : Nat := 6*w1667H
def w1667Q : Nat := w1667N+1
def w1667U : Nat := 13590*(w1667N/5000)
private theorem w1667BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1667BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1667BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1667BasePrime51607 : Nat.Prime 51607 := by norm_num
private theorem w1667BasePrime21571727 : Nat.Prime 21571727 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11,1),(19,1),(51607,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1667BasePrime2 | exact w1667BasePrime11 | exact w1667BasePrime19 | exact w1667BasePrime51607
  · decide +kernel
theorem w1667PrimeP : w1667P.Prime := w1667BasePrime21571727
theorem w1667PrimeQ : w1667Q.Prime :=
  prime_power_pocklington_fast w1667P 485 w1667Q 2 w1667PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1667Window : intervalExcluded (w1667N+1) w1667U :=
  prime_power_adjacent_window w1667P 484 w1667Q w1667N w1667U 16 2
    w1667PrimeP w1667PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1667Complete : intervalExcluded 2 w1667U :=
  intervalExcluded_join _ _ _ _ w1666Complete w1667Window (by decide +kernel)
theorem gap_at_least_three_w1667 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1667U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1667Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1667PrimeQ
#print axioms w1667Window
#print axioms gap_at_least_three_w1667
end Erdos287
