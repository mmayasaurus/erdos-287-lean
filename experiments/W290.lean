module
public import W289
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w290P : Nat := 1037339
def w290H : Nat := w290P^549
def w290N : Nat := 2*w290H
def w290Q : Nat := w290N+1
def w290U : Nat := 13590*(w290N/5000)
private theorem w290BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w290BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w290BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w290BasePrime1037339 : Nat.Prime 1037339 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(59,2),(149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w290BasePrime2 | exact w290BasePrime59 | exact w290BasePrime149
  · decide +kernel
theorem w290PrimeP : w290P.Prime := w290BasePrime1037339
theorem w290PrimeQ : w290Q.Prime :=
  prime_power_pocklington_fast w290P 549 w290Q 2 w290PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w290Window : intervalExcluded (w290N+1) w290U :=
  prime_power_adjacent_window w290P 548 w290Q w290N w290U 5 2
    w290PrimeP w290PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w290Complete : intervalExcluded 2 w290U :=
  intervalExcluded_join _ _ _ _ w289Complete w290Window (by decide +kernel)
theorem gap_at_least_three_w290 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w290U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w290Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w290PrimeQ
#print axioms w290Window
#print axioms gap_at_least_three_w290
end Erdos287
