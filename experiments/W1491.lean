module
public import W1490
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1491P : Nat := 27970211
def w1491H : Nat := w1491P^473
def w1491N : Nat := 2*w1491H
def w1491Q : Nat := w1491N+1
def w1491U : Nat := 13590*(w1491N/5000)
private theorem w1491BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1491BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1491BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1491BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1491BasePrime2243 : Nat.Prime 2243 := by norm_num
private theorem w1491BasePrime27970211 : Nat.Prime 27970211 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(29,1),(43,1),(2243,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1491BasePrime2 | exact w1491BasePrime5 | exact w1491BasePrime29 | exact w1491BasePrime43 | exact w1491BasePrime2243
  · decide +kernel
theorem w1491PrimeP : w1491P.Prime := w1491BasePrime27970211
theorem w1491PrimeQ : w1491Q.Prime :=
  prime_power_pocklington_fast w1491P 473 w1491Q 2 w1491PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1491Window : intervalExcluded (w1491N+1) w1491U :=
  prime_power_adjacent_window w1491P 472 w1491Q w1491N w1491U 5 2
    w1491PrimeP w1491PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1491Complete : intervalExcluded 2 w1491U :=
  intervalExcluded_join _ _ _ _ w1490Complete w1491Window (by decide +kernel)
theorem gap_at_least_three_w1491 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1491U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1491Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1491PrimeQ
#print axioms w1491Window
#print axioms gap_at_least_three_w1491
end Erdos287
