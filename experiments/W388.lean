module
public import W387
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w388P : Nat := 4818181
def w388H : Nat := w388P^497
def w388N : Nat := 6*w388H
def w388Q : Nat := w388N+1
def w388U : Nat := 13590*(w388N/5000)
private theorem w388BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w388BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w388BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w388BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w388BasePrime613 : Nat.Prime 613 := by norm_num
private theorem w388BasePrime4818181 : Nat.Prime 4818181 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(131,1),(613,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w388BasePrime2 | exact w388BasePrime3 | exact w388BasePrime5 | exact w388BasePrime131 | exact w388BasePrime613
  · decide +kernel
theorem w388PrimeP : w388P.Prime := w388BasePrime4818181
theorem w388PrimeQ : w388Q.Prime :=
  prime_power_pocklington_fast w388P 497 w388Q 2 w388PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w388Window : intervalExcluded (w388N+1) w388U :=
  prime_power_adjacent_window w388P 496 w388Q w388N w388U 16 2
    w388PrimeP w388PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w388Complete : intervalExcluded 2 w388U :=
  intervalExcluded_join _ _ _ _ w387Complete w388Window (by decide +kernel)
theorem gap_at_least_three_w388 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w388U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w388Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w388PrimeQ
#print axioms w388Window
#print axioms gap_at_least_three_w388
end Erdos287
