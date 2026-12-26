module
public import W825
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w826P : Nat := 3568883
def w826H : Nat := w826P^519
def w826N : Nat := 6*w826H
def w826Q : Nat := w826N+1
def w826U : Nat := 13590*(w826N/5000)
private theorem w826BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w826BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w826BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w826BasePrime6373 : Nat.Prime 6373 := by norm_num
private theorem w826BasePrime1784441 : Nat.Prime 1784441 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(7,1),(6373,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w826BasePrime2 | exact w826BasePrime5 | exact w826BasePrime7 | exact w826BasePrime6373
  · decide +kernel
private theorem w826BasePrime3568883 : Nat.Prime 3568883 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(1784441,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w826BasePrime2 | exact w826BasePrime1784441
  · decide +kernel
theorem w826PrimeP : w826P.Prime := w826BasePrime3568883
theorem w826PrimeQ : w826Q.Prime :=
  prime_power_pocklington_fast w826P 519 w826Q 2 w826PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w826Window : intervalExcluded (w826N+1) w826U :=
  prime_power_adjacent_window w826P 518 w826Q w826N w826U 16 2
    w826PrimeP w826PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w826Complete : intervalExcluded 2 w826U :=
  intervalExcluded_join _ _ _ _ w825Complete w826Window (by decide +kernel)
theorem gap_at_least_three_w826 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w826U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w826Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w826PrimeQ
#print axioms w826Window
#print axioms gap_at_least_three_w826
end Erdos287
