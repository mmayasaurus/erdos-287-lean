module
public import W1720
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1721P : Nat := 876763753
def w1721H : Nat := w1721P^399
def w1721N : Nat := 4*w1721H
def w1721Q : Nat := w1721N+1
def w1721U : Nat := 13590*(w1721N/5000)
private theorem w1721BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1721BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1721BasePrime199 : Nat.Prime 199 := by norm_num
private theorem w1721BasePrime183577 : Nat.Prime 183577 := by norm_num
private theorem w1721BasePrime876763753 : Nat.Prime 876763753 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(199,1),(183577,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1721BasePrime2 | exact w1721BasePrime3 | exact w1721BasePrime199 | exact w1721BasePrime183577
  · decide +kernel
theorem w1721PrimeP : w1721P.Prime := w1721BasePrime876763753
theorem w1721PrimeQ : w1721Q.Prime :=
  prime_power_pocklington_fast w1721P 399 w1721Q 2 w1721PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1721Window : intervalExcluded (w1721N+1) w1721U :=
  prime_power_adjacent_window w1721P 398 w1721Q w1721N w1721U 10 2
    w1721PrimeP w1721PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1721Complete : intervalExcluded 2 w1721U :=
  intervalExcluded_join _ _ _ _ w1720Complete w1721Window (by decide +kernel)
theorem gap_at_least_three_w1721 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1721U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1721Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1721PrimeQ
#print axioms w1721Window
#print axioms gap_at_least_three_w1721
end Erdos287
