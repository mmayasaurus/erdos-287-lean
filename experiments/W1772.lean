module
public import W1771
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1772P : Nat := 12706638279851
def w1772H : Nat := w1772P^273
def w1772N : Nat := 6*w1772H
def w1772Q : Nat := w1772N+1
def w1772U : Nat := 13590*(w1772N/5000)
private theorem w1772BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1772BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1772BasePrime431 : Nat.Prime 431 := by norm_num
private theorem w1772BasePrime557 : Nat.Prime 557 := by norm_num
private theorem w1772BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1772BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1772BasePrime479 : Nat.Prime 479 := by norm_num
private theorem w1772BasePrime1058591 : Nat.Prime 1058591 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,1),(5,1),(13,1),(17,1),(479,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1772BasePrime2 | exact w1772BasePrime5 | exact w1772BasePrime13 | exact w1772BasePrime17 | exact w1772BasePrime479
  · decide +kernel
private theorem w1772BasePrime12706638279851 : Nat.Prime 12706638279851 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,2),(431,1),(557,1),(1058591,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1772BasePrime2 | exact w1772BasePrime5 | exact w1772BasePrime431 | exact w1772BasePrime557 | exact w1772BasePrime1058591
  · decide +kernel
theorem w1772PrimeP : w1772P.Prime := w1772BasePrime12706638279851
theorem w1772PrimeQ : w1772Q.Prime :=
  prime_power_pocklington_fast w1772P 273 w1772Q 2 w1772PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1772Window : intervalExcluded (w1772N+1) w1772U :=
  prime_power_adjacent_window w1772P 272 w1772Q w1772N w1772U 16 2
    w1772PrimeP w1772PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1772Complete : intervalExcluded 2 w1772U :=
  intervalExcluded_join _ _ _ _ w1771Complete w1772Window (by decide +kernel)
theorem gap_at_least_three_w1772 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1772U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1772Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1772PrimeQ
#print axioms w1772Window
#print axioms gap_at_least_three_w1772
end Erdos287
