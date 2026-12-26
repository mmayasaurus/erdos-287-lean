module
public import W788
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w789P : Nat := 4616587
def w789H : Nat := w789P^509
def w789N : Nat := 6*w789H
def w789Q : Nat := w789N+1
def w789U : Nat := 13590*(w789N/5000)
private theorem w789BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w789BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w789BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w789BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w789BasePrime181 : Nat.Prime 181 := by norm_num
private theorem w789BasePrime4616587 : Nat.Prime 4616587 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(13,1),(109,1),(181,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w789BasePrime2 | exact w789BasePrime3 | exact w789BasePrime13 | exact w789BasePrime109 | exact w789BasePrime181
  · decide +kernel
theorem w789PrimeP : w789P.Prime := w789BasePrime4616587
theorem w789PrimeQ : w789Q.Prime :=
  prime_power_pocklington_fast w789P 509 w789Q 2 w789PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w789Window : intervalExcluded (w789N+1) w789U :=
  prime_power_adjacent_window w789P 508 w789Q w789N w789U 16 2
    w789PrimeP w789PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w789Complete : intervalExcluded 2 w789U :=
  intervalExcluded_join _ _ _ _ w788Complete w789Window (by decide +kernel)
theorem gap_at_least_three_w789 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w789U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w789Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w789PrimeQ
#print axioms w789Window
#print axioms gap_at_least_three_w789
end Erdos287
