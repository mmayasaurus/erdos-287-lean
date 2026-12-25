module
public import W446
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w447P : Nat := 2784653
def w447H : Nat := w447P^517
def w447N : Nat := 2*w447H
def w447Q : Nat := w447N+1
def w447U : Nat := 13590*(w447N/5000)
private theorem w447BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w447BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w447BasePrime53551 : Nat.Prime 53551 := by norm_num
private theorem w447BasePrime2784653 : Nat.Prime 2784653 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(13,1),(53551,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w447BasePrime2 | exact w447BasePrime13 | exact w447BasePrime53551
  · decide +kernel
theorem w447PrimeP : w447P.Prime := w447BasePrime2784653
theorem w447PrimeQ : w447Q.Prime :=
  prime_power_pocklington_fast w447P 517 w447Q 2 w447PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w447Window : intervalExcluded (w447N+1) w447U :=
  prime_power_adjacent_window w447P 516 w447Q w447N w447U 5 2
    w447PrimeP w447PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w447Complete : intervalExcluded 2 w447U :=
  intervalExcluded_join _ _ _ _ w446Complete w447Window (by decide +kernel)
theorem gap_at_least_three_w447 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w447U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w447Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w447PrimeQ
#print axioms w447Window
#print axioms gap_at_least_three_w447
end Erdos287
