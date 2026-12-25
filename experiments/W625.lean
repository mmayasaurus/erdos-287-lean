module
public import W624
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w625P : Nat := 4425403
def w625H : Nat := w625P^506
def w625N : Nat := 4*w625H
def w625Q : Nat := w625N+1
def w625U : Nat := 13590*(w625N/5000)
private theorem w625BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w625BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w625BasePrime737567 : Nat.Prime 737567 := by norm_num
private theorem w625BasePrime4425403 : Nat.Prime 4425403 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(737567,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w625BasePrime2 | exact w625BasePrime3 | exact w625BasePrime737567
  · decide +kernel
theorem w625PrimeP : w625P.Prime := w625BasePrime4425403
theorem w625PrimeQ : w625Q.Prime :=
  prime_power_pocklington_fast w625P 506 w625Q 2 w625PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w625Window : intervalExcluded (w625N+1) w625U :=
  prime_power_adjacent_window w625P 505 w625Q w625N w625U 10 2
    w625PrimeP w625PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w625Complete : intervalExcluded 2 w625U :=
  intervalExcluded_join _ _ _ _ w624Complete w625Window (by decide +kernel)
theorem gap_at_least_three_w625 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w625U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w625Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w625PrimeQ
#print axioms w625Window
#print axioms gap_at_least_three_w625
end Erdos287
