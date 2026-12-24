module
public import W265
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w266P : Nat := 4598749
def w266H : Nat := w266P^495
def w266N : Nat := 4*w266H
def w266Q : Nat := w266N+1
def w266U : Nat := 13590*(w266N/5000)
private theorem w266BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w266BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w266BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w266BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w266BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w266BasePrime4598749 : Nat.Prime 4598749 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(7,2),(11,1),(79,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w266BasePrime2 | exact w266BasePrime3 | exact w266BasePrime7 | exact w266BasePrime11 | exact w266BasePrime79
  · decide +kernel
theorem w266PrimeP : w266P.Prime := w266BasePrime4598749
theorem w266PrimeQ : w266Q.Prime :=
  prime_power_pocklington_fast w266P 495 w266Q 2 w266PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w266Window : intervalExcluded (w266N+1) w266U :=
  prime_power_adjacent_window w266P 494 w266Q w266N w266U 10 2
    w266PrimeP w266PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w266Complete : intervalExcluded 2 w266U :=
  intervalExcluded_join _ _ _ _ w265Complete w266Window (by decide +kernel)
theorem gap_at_least_three_w266 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w266U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w266Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w266PrimeQ
#print axioms w266Window
#print axioms gap_at_least_three_w266
end Erdos287
