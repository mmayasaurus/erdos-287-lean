module
public import W754
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w755P : Nat := 7481152901
def w755H : Nat := w755P^343
def w755N : Nat := 6*w755H
def w755Q : Nat := w755N+1
def w755U : Nat := 13590*(w755N/5000)
private theorem w755BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w755BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w755BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w755BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w755BasePrime133831 : Nat.Prime 133831 := by norm_num
private theorem w755BasePrime7481152901 : Nat.Prime 7481152901 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,2),(13,1),(43,1),(133831,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w755BasePrime2 | exact w755BasePrime5 | exact w755BasePrime13 | exact w755BasePrime43 | exact w755BasePrime133831
  · decide +kernel
theorem w755PrimeP : w755P.Prime := w755BasePrime7481152901
theorem w755PrimeQ : w755Q.Prime :=
  prime_power_pocklington_fast w755P 343 w755Q 2 w755PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w755Window : intervalExcluded (w755N+1) w755U :=
  prime_power_adjacent_window w755P 342 w755Q w755N w755U 16 2
    w755PrimeP w755PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w755Complete : intervalExcluded 2 w755U :=
  intervalExcluded_join _ _ _ _ w754Complete w755Window (by decide +kernel)
theorem gap_at_least_three_w755 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w755U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w755Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w755PrimeQ
#print axioms w755Window
#print axioms gap_at_least_three_w755
end Erdos287
