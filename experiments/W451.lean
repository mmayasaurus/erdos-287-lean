module
public import W450
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w451P : Nat := 493089290153
def w451H : Nat := w451P^285
def w451N : Nat := 2*w451H
def w451Q : Nat := w451N+1
def w451U : Nat := 13590*(w451N/5000)
private theorem w451BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w451BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w451BasePrime11491 : Nat.Prime 11491 := by norm_num
private theorem w451BasePrime60953 : Nat.Prime 60953 := by norm_num
private theorem w451BasePrime1400821847 : Nat.Prime 1400821847 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11491,1),(60953,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w451BasePrime2 | exact w451BasePrime11491 | exact w451BasePrime60953
  · decide +kernel
private theorem w451BasePrime61636161269 : Nat.Prime 61636161269 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(11,1),(1400821847,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w451BasePrime2 | exact w451BasePrime11 | exact w451BasePrime1400821847
  · decide +kernel
private theorem w451BasePrime493089290153 : Nat.Prime 493089290153 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(61636161269,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w451BasePrime2 | exact w451BasePrime61636161269
  · decide +kernel
theorem w451PrimeP : w451P.Prime := w451BasePrime493089290153
theorem w451PrimeQ : w451Q.Prime :=
  prime_power_pocklington_fast w451P 285 w451Q 2 w451PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w451Window : intervalExcluded (w451N+1) w451U :=
  prime_power_adjacent_window w451P 284 w451Q w451N w451U 5 2
    w451PrimeP w451PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w451Complete : intervalExcluded 2 w451U :=
  intervalExcluded_join _ _ _ _ w450Complete w451Window (by decide +kernel)
theorem gap_at_least_three_w451 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w451U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w451Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w451PrimeQ
#print axioms w451Window
#print axioms gap_at_least_three_w451
end Erdos287
