module
public import W1354
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1355P : Nat := 37214724929
def w1355H : Nat := w1355P^331
def w1355N : Nat := 2*w1355H
def w1355Q : Nat := w1355N+1
def w1355U : Nat := 13590*(w1355N/5000)
private theorem w1355BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1355BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1355BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w1355BasePrime673 : Nat.Prime 673 := by norm_num
private theorem w1355BasePrime809 : Nat.Prime 809 := by norm_num
private theorem w1355BasePrime581480077 : Nat.Prime 581480077 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(89,1),(673,1),(809,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1355BasePrime2 | exact w1355BasePrime3 | exact w1355BasePrime89 | exact w1355BasePrime673 | exact w1355BasePrime809
  · decide +kernel
private theorem w1355BasePrime37214724929 : Nat.Prime 37214724929 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,6),(581480077,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1355BasePrime2 | exact w1355BasePrime581480077
  · decide +kernel
theorem w1355PrimeP : w1355P.Prime := w1355BasePrime37214724929
theorem w1355PrimeQ : w1355Q.Prime :=
  prime_power_pocklington_fast w1355P 331 w1355Q 2 w1355PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1355Window : intervalExcluded (w1355N+1) w1355U :=
  prime_power_adjacent_window w1355P 330 w1355Q w1355N w1355U 5 2
    w1355PrimeP w1355PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1355Complete : intervalExcluded 2 w1355U :=
  intervalExcluded_join _ _ _ _ w1354Complete w1355Window (by decide +kernel)
theorem gap_at_least_three_w1355 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1355U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1355Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1355PrimeQ
#print axioms w1355Window
#print axioms gap_at_least_three_w1355
end Erdos287
