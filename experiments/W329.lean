module
public import W328
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w329P : Nat := 22078276183
def w329H : Nat := w329P^320
def w329N : Nat := 6*w329H
def w329Q : Nat := w329N+1
def w329U : Nat := 13590*(w329N/5000)
private theorem w329BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w329BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w329BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w329BasePrime197 : Nat.Prime 197 := by norm_num
private theorem w329BasePrime37061 : Nat.Prime 37061 := by norm_num
private theorem w329BasePrime29204069 : Nat.Prime 29204069 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(197,1),(37061,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w329BasePrime2 | exact w329BasePrime197 | exact w329BasePrime37061
  · decide +kernel
private theorem w329BasePrime1226570899 : Nat.Prime 1226570899 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(3,1),(7,1),(29204069,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w329BasePrime2 | exact w329BasePrime3 | exact w329BasePrime7 | exact w329BasePrime29204069
  · decide +kernel
private theorem w329BasePrime22078276183 : Nat.Prime 22078276183 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,2),(1226570899,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w329BasePrime2 | exact w329BasePrime3 | exact w329BasePrime1226570899
  · decide +kernel
theorem w329PrimeP : w329P.Prime := w329BasePrime22078276183
theorem w329PrimeQ : w329Q.Prime :=
  prime_power_pocklington_fast w329P 320 w329Q 2 w329PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w329Window : intervalExcluded (w329N+1) w329U :=
  prime_power_adjacent_window w329P 319 w329Q w329N w329U 16 2
    w329PrimeP w329PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w329Complete : intervalExcluded 2 w329U :=
  intervalExcluded_join _ _ _ _ w328Complete w329Window (by decide +kernel)
theorem gap_at_least_three_w329 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w329U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w329Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w329PrimeQ
#print axioms w329Window
#print axioms gap_at_least_three_w329
end Erdos287
