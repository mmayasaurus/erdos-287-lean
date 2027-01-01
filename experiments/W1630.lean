module
public import W1629
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1630P : Nat := 12996575203
def w1630H : Nat := w1630P^351
def w1630N : Nat := 6*w1630H
def w1630Q : Nat := w1630N+1
def w1630U : Nat := 13590*(w1630N/5000)
private theorem w1630BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1630BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1630BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1630BasePrime283 : Nat.Prime 283 := by norm_num
private theorem w1630BasePrime588773 : Nat.Prime 588773 := by norm_num
private theorem w1630BasePrime12996575203 : Nat.Prime 12996575203 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(13,1),(283,1),(588773,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1630BasePrime2 | exact w1630BasePrime3 | exact w1630BasePrime13 | exact w1630BasePrime283 | exact w1630BasePrime588773
  · decide +kernel
theorem w1630PrimeP : w1630P.Prime := w1630BasePrime12996575203
theorem w1630PrimeQ : w1630Q.Prime :=
  prime_power_pocklington_fast w1630P 351 w1630Q 2 w1630PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1630Window : intervalExcluded (w1630N+1) w1630U :=
  prime_power_adjacent_window w1630P 350 w1630Q w1630N w1630U 16 2
    w1630PrimeP w1630PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1630Complete : intervalExcluded 2 w1630U :=
  intervalExcluded_join _ _ _ _ w1629Complete w1630Window (by decide +kernel)
theorem gap_at_least_three_w1630 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1630U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1630Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1630PrimeQ
#print axioms w1630Window
#print axioms gap_at_least_three_w1630
end Erdos287
