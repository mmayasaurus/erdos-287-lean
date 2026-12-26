module
public import W705
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w706P : Nat := 8131733
def w706H : Nat := w706P^489
def w706N : Nat := 2*w706H
def w706Q : Nat := w706N+1
def w706U : Nat := 13590*(w706N/5000)
private theorem w706BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w706BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w706BasePrime290419 : Nat.Prime 290419 := by norm_num
private theorem w706BasePrime8131733 : Nat.Prime 8131733 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(290419,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w706BasePrime2 | exact w706BasePrime7 | exact w706BasePrime290419
  · decide +kernel
theorem w706PrimeP : w706P.Prime := w706BasePrime8131733
theorem w706PrimeQ : w706Q.Prime :=
  prime_power_pocklington_fast w706P 489 w706Q 2 w706PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w706Window : intervalExcluded (w706N+1) w706U :=
  prime_power_adjacent_window w706P 488 w706Q w706N w706U 5 2
    w706PrimeP w706PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w706Complete : intervalExcluded 2 w706U :=
  intervalExcluded_join _ _ _ _ w705Complete w706Window (by decide +kernel)
theorem gap_at_least_three_w706 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w706U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w706Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w706PrimeQ
#print axioms w706Window
#print axioms gap_at_least_three_w706
end Erdos287
