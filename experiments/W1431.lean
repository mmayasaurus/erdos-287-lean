module
public import W1430
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1431P : Nat := 198477711163
def w1431H : Nat := w1431P^311
def w1431N : Nat := 6*w1431H
def w1431Q : Nat := w1431N+1
def w1431U : Nat := 13590*(w1431N/5000)
private theorem w1431BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1431BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1431BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1431BasePrime1471 : Nat.Prime 1471 := by norm_num
private theorem w1431BasePrime45707 : Nat.Prime 45707 := by norm_num
private theorem w1431BasePrime11026539509 : Nat.Prime 11026539509 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(41,1),(1471,1),(45707,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1431BasePrime2 | exact w1431BasePrime41 | exact w1431BasePrime1471 | exact w1431BasePrime45707
  · decide +kernel
private theorem w1431BasePrime198477711163 : Nat.Prime 198477711163 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(11026539509,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1431BasePrime2 | exact w1431BasePrime3 | exact w1431BasePrime11026539509
  · decide +kernel
theorem w1431PrimeP : w1431P.Prime := w1431BasePrime198477711163
theorem w1431PrimeQ : w1431Q.Prime :=
  prime_power_pocklington_fast w1431P 311 w1431Q 2 w1431PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1431Window : intervalExcluded (w1431N+1) w1431U :=
  prime_power_adjacent_window w1431P 310 w1431Q w1431N w1431U 16 2
    w1431PrimeP w1431PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1431Complete : intervalExcluded 2 w1431U :=
  intervalExcluded_join _ _ _ _ w1430Complete w1431Window (by decide +kernel)
theorem gap_at_least_three_w1431 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1431U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1431Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1431PrimeQ
#print axioms w1431Window
#print axioms gap_at_least_three_w1431
end Erdos287
