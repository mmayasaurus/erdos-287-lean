module
public import W718
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w719P : Nat := 1873019
def w719H : Nat := w719P^539
def w719N : Nat := 2*w719H
def w719Q : Nat := w719N+1
def w719U : Nat := 13590*(w719N/5000)
private theorem w719BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w719BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w719BasePrime353 : Nat.Prime 353 := by norm_num
private theorem w719BasePrime379 : Nat.Prime 379 := by norm_num
private theorem w719BasePrime1873019 : Nat.Prime 1873019 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(353,1),(379,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w719BasePrime2 | exact w719BasePrime7 | exact w719BasePrime353 | exact w719BasePrime379
  · decide +kernel
theorem w719PrimeP : w719P.Prime := w719BasePrime1873019
theorem w719PrimeQ : w719Q.Prime :=
  prime_power_pocklington_fast w719P 539 w719Q 2 w719PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w719Window : intervalExcluded (w719N+1) w719U :=
  prime_power_adjacent_window w719P 538 w719Q w719N w719U 5 2
    w719PrimeP w719PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w719Complete : intervalExcluded 2 w719U :=
  intervalExcluded_join _ _ _ _ w718Complete w719Window (by decide +kernel)
theorem gap_at_least_three_w719 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w719U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w719Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w719PrimeQ
#print axioms w719Window
#print axioms gap_at_least_three_w719
end Erdos287
