module
public import W1486
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1487P : Nat := 22430663
def w1487H : Nat := w1487P^479
def w1487N : Nat := 6*w1487H
def w1487Q : Nat := w1487N+1
def w1487U : Nat := 13590*(w1487N/5000)
private theorem w1487BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1487BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1487BasePrime167393 : Nat.Prime 167393 := by norm_num
private theorem w1487BasePrime22430663 : Nat.Prime 22430663 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(67,1),(167393,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1487BasePrime2 | exact w1487BasePrime67 | exact w1487BasePrime167393
  · decide +kernel
theorem w1487PrimeP : w1487P.Prime := w1487BasePrime22430663
theorem w1487PrimeQ : w1487Q.Prime :=
  prime_power_pocklington_fast w1487P 479 w1487Q 2 w1487PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1487Window : intervalExcluded (w1487N+1) w1487U :=
  prime_power_adjacent_window w1487P 478 w1487Q w1487N w1487U 16 2
    w1487PrimeP w1487PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1487Complete : intervalExcluded 2 w1487U :=
  intervalExcluded_join _ _ _ _ w1486Complete w1487Window (by decide +kernel)
theorem gap_at_least_three_w1487 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1487U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1487Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1487PrimeQ
#print axioms w1487Window
#print axioms gap_at_least_three_w1487
end Erdos287
