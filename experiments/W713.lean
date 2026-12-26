module
public import W712
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w713P : Nat := 33733043
def w713H : Nat := w713P^449
def w713N : Nat := 2*w713H
def w713Q : Nat := w713N+1
def w713U : Nat := 13590*(w713N/5000)
private theorem w713BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w713BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w713BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w713BasePrime104761 : Nat.Prime 104761 := by norm_num
private theorem w713BasePrime33733043 : Nat.Prime 33733043 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(23,1),(104761,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w713BasePrime2 | exact w713BasePrime7 | exact w713BasePrime23 | exact w713BasePrime104761
  · decide +kernel
theorem w713PrimeP : w713P.Prime := w713BasePrime33733043
theorem w713PrimeQ : w713Q.Prime :=
  prime_power_pocklington_fast w713P 449 w713Q 2 w713PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w713Window : intervalExcluded (w713N+1) w713U :=
  prime_power_adjacent_window w713P 448 w713Q w713N w713U 5 2
    w713PrimeP w713PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w713Complete : intervalExcluded 2 w713U :=
  intervalExcluded_join _ _ _ _ w712Complete w713Window (by decide +kernel)
theorem gap_at_least_three_w713 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w713U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w713Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w713PrimeQ
#print axioms w713Window
#print axioms gap_at_least_three_w713
end Erdos287
