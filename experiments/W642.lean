module
public import W641
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w642P : Nat := 6739477
def w642H : Nat := w642P^493
def w642N : Nat := 6*w642H
def w642Q : Nat := w642N+1
def w642U : Nat := 13590*(w642N/5000)
private theorem w642BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w642BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w642BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w642BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w642BasePrime353 : Nat.Prime 353 := by norm_num
private theorem w642BasePrime6739477 : Nat.Prime 6739477 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(37,1),(43,1),(353,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w642BasePrime2 | exact w642BasePrime3 | exact w642BasePrime37 | exact w642BasePrime43 | exact w642BasePrime353
  · decide +kernel
theorem w642PrimeP : w642P.Prime := w642BasePrime6739477
theorem w642PrimeQ : w642Q.Prime :=
  prime_power_pocklington_fast w642P 493 w642Q 2 w642PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w642Window : intervalExcluded (w642N+1) w642U :=
  prime_power_adjacent_window w642P 492 w642Q w642N w642U 16 2
    w642PrimeP w642PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w642Complete : intervalExcluded 2 w642U :=
  intervalExcluded_join _ _ _ _ w641Complete w642Window (by decide +kernel)
theorem gap_at_least_three_w642 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w642U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w642Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w642PrimeQ
#print axioms w642Window
#print axioms gap_at_least_three_w642
end Erdos287
