module
public import W1751
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1752P : Nat := 5686133
def w1752H : Nat := w1752P^529
def w1752N : Nat := 6*w1752H
def w1752Q : Nat := w1752N+1
def w1752U : Nat := 13590*(w1752N/5000)
private theorem w1752BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1752BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w1752BasePrime6101 : Nat.Prime 6101 := by norm_num
private theorem w1752BasePrime5686133 : Nat.Prime 5686133 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(233,1),(6101,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1752BasePrime2 | exact w1752BasePrime233 | exact w1752BasePrime6101
  · decide +kernel
theorem w1752PrimeP : w1752P.Prime := w1752BasePrime5686133
theorem w1752PrimeQ : w1752Q.Prime :=
  prime_power_pocklington_fast w1752P 529 w1752Q 2 w1752PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1752Window : intervalExcluded (w1752N+1) w1752U :=
  prime_power_adjacent_window w1752P 528 w1752Q w1752N w1752U 16 2
    w1752PrimeP w1752PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1752Complete : intervalExcluded 2 w1752U :=
  intervalExcluded_join _ _ _ _ w1751Complete w1752Window (by decide +kernel)
theorem gap_at_least_three_w1752 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1752U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1752Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1752PrimeQ
#print axioms w1752Window
#print axioms gap_at_least_three_w1752
end Erdos287
