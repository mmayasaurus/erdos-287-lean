module
public import W1278
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1279P : Nat := 3561443
def w1279H : Nat := w1279P^532
def w1279N : Nat := 6*w1279H
def w1279Q : Nat := w1279N+1
def w1279U : Nat := 13590*(w1279N/5000)
private theorem w1279BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1279BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w1279BasePrime10663 : Nat.Prime 10663 := by norm_num
private theorem w1279BasePrime3561443 : Nat.Prime 3561443 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(167,1),(10663,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1279BasePrime2 | exact w1279BasePrime167 | exact w1279BasePrime10663
  · decide +kernel
theorem w1279PrimeP : w1279P.Prime := w1279BasePrime3561443
theorem w1279PrimeQ : w1279Q.Prime :=
  prime_power_pocklington_fast w1279P 532 w1279Q 2 w1279PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1279Window : intervalExcluded (w1279N+1) w1279U :=
  prime_power_adjacent_window w1279P 531 w1279Q w1279N w1279U 16 2
    w1279PrimeP w1279PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1279Complete : intervalExcluded 2 w1279U :=
  intervalExcluded_join _ _ _ _ w1278Complete w1279Window (by decide +kernel)
theorem gap_at_least_three_w1279 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1279U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1279Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1279PrimeQ
#print axioms w1279Window
#print axioms gap_at_least_three_w1279
end Erdos287
