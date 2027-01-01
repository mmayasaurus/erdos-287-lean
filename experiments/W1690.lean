module
public import W1689
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1690P : Nat := 218778577
def w1690H : Nat := w1690P^427
def w1690N : Nat := 6*w1690H
def w1690Q : Nat := w1690N+1
def w1690U : Nat := 13590*(w1690N/5000)
private theorem w1690BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1690BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1690BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1690BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1690BasePrime11657 : Nat.Prime 11657 := by norm_num
private theorem w1690BasePrime218778577 : Nat.Prime 218778577 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,4),(3,1),(17,1),(23,1),(11657,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1690BasePrime2 | exact w1690BasePrime3 | exact w1690BasePrime17 | exact w1690BasePrime23 | exact w1690BasePrime11657
  · decide +kernel
theorem w1690PrimeP : w1690P.Prime := w1690BasePrime218778577
theorem w1690PrimeQ : w1690Q.Prime :=
  prime_power_pocklington_fast w1690P 427 w1690Q 2 w1690PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1690Window : intervalExcluded (w1690N+1) w1690U :=
  prime_power_adjacent_window w1690P 426 w1690Q w1690N w1690U 16 2
    w1690PrimeP w1690PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1690Complete : intervalExcluded 2 w1690U :=
  intervalExcluded_join _ _ _ _ w1689Complete w1690Window (by decide +kernel)
theorem gap_at_least_three_w1690 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1690U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1690Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1690PrimeQ
#print axioms w1690Window
#print axioms gap_at_least_three_w1690
end Erdos287
